"""Benchmark externo reprodutível para triagem por priors fixados.

Os kernels são construídos antes da cronometragem, pois esse custo é comum às
duas estratégias comparadas. Cada representação aplica oito projeções
inteiras, tratadas como fases equiprováveis e não observadas, e quantiza cada
projeção em 16 códigos por postos. O protocolo não usa os alvos para construir
as representações.

Todas as decisões de descarte usam valores de Bayes em aritmética racional.
O HiGHS é usado somente para propor decodificadores e priors; os limites
publicados são recomputados pelo solucionador híbrido existente.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
import hashlib
import json
import platform
import statistics
import time
from typing import Any, Sequence

import numpy as np

from certified_runtime import (
    BilateralDecision,
    bilateral_decision,
    certified_scheduler_choice,
    global_bilateral_gap,
)
from pom_audit.general_kernel import dual_bayes_certificate, primal_risk


REPRESENTATIONS = 48
OUTPUTS = 16
PHASES = 8
BANK_SIZE = 5
TIMING_REPEATS = 3


@dataclass(frozen=True)
class DatasetSpec:
    name: str
    features: np.ndarray
    targets: tuple[F, ...]
    selected_indices: tuple[int, ...]
    source: str
    seed: int


def _array_sha256(array: np.ndarray) -> str:
    contiguous = np.ascontiguousarray(array)
    digest = hashlib.sha256()
    digest.update(str(contiguous.dtype).encode("ascii"))
    digest.update(b"\0")
    digest.update(str(tuple(contiguous.shape)).encode("ascii"))
    digest.update(b"\0")
    digest.update(contiguous.tobytes())
    return digest.hexdigest()


def _integer_features(values: np.ndarray, multiplier: int = 1) -> np.ndarray:
    scaled = np.rint(np.asarray(values, dtype=np.float64) * multiplier)
    if not np.isfinite(scaled).all():
        raise ValueError("características não finitas")
    return scaled.astype(np.int64)


def load_benchmark_datasets() -> tuple[DatasetSpec, ...]:
    """Carrega duas bases empacotadas pelo scikit-learn e um controle sintético."""

    from sklearn.datasets import load_diabetes, load_digits

    synthetic_rng = np.random.default_rng(91021)
    synthetic_x = synthetic_rng.integers(-8, 9, size=(128, 12), dtype=np.int64)
    synthetic_noise = synthetic_rng.integers(-2, 3, size=128, dtype=np.int64)
    synthetic_y = (
        4 * synthetic_x[:, 0]
        - 3 * synthetic_x[:, 1]
        + 2 * synthetic_x[:, 2]
        + synthetic_noise
    )

    diabetes = load_diabetes()
    diabetes_rng = np.random.default_rng(27183)
    diabetes_indices = tuple(
        sorted(
            int(index)
            for index in diabetes_rng.choice(
                len(diabetes.target),
                size=192,
                replace=False,
            )
        )
    )
    diabetes_x = _integer_features(
        diabetes.data[list(diabetes_indices)],
        multiplier=100_000,
    )
    diabetes_y = np.rint(diabetes.target[list(diabetes_indices)]).astype(np.int64)

    digits = load_digits()
    digits_rng = np.random.default_rng(31415)
    selected_digits: list[int] = []
    for label in range(10):
        available = np.flatnonzero(digits.target.astype(int) == label)
        count = 26 if label < 6 else 25
        selected_digits.extend(
            int(index)
            for index in digits_rng.choice(available, size=count, replace=False)
        )
    digits_indices = tuple(sorted(selected_digits))
    if len(digits_indices) != 256:
        raise ArithmeticError("amostra estratificada de dígitos incorreta")
    digits_x = _integer_features(digits.data[list(digits_indices)])
    digits_y = digits.target[list(digits_indices)].astype(np.int64)

    datasets = (
        DatasetSpec(
            name="synthetic",
            features=synthetic_x,
            targets=tuple(F(int(value)) for value in synthetic_y),
            selected_indices=tuple(range(128)),
            source="deterministic_integer_generator",
            seed=91021,
        ),
        DatasetSpec(
            name="diabetes",
            features=diabetes_x,
            targets=tuple(F(int(value)) for value in diabetes_y),
            selected_indices=diabetes_indices,
            source="sklearn.datasets.load_diabetes",
            seed=27183,
        ),
        DatasetSpec(
            name="digits",
            features=digits_x,
            targets=tuple(F(int(value)) for value in digits_y),
            selected_indices=digits_indices,
            source="sklearn.datasets.load_digits",
            seed=31415,
        ),
    )
    for dataset in datasets:
        if (
            dataset.features.ndim != 2
            or len(dataset.features) != len(dataset.targets)
            or len(dataset.targets) < 2
        ):
            raise ArithmeticError("base experimental inválida")
    return datasets


def _projection_weights(
    feature_count: int,
    candidate: int,
    phase: int,
    seed: int,
) -> np.ndarray:
    density_cycle = (0.125, 0.25, 0.5, 1.0)
    active = max(
        1,
        min(
            feature_count,
            int(round(feature_count * density_cycle[candidate % 4])),
        ),
    )
    local_seed = seed + 104_729 * (candidate + 1) + 10_007 * (phase + 1)
    rng = np.random.default_rng(local_seed)
    indices = rng.choice(feature_count, size=active, replace=False)
    weights = np.zeros(feature_count, dtype=np.int64)
    magnitudes = rng.integers(1, 4, size=active, dtype=np.int64)
    signs = rng.choice(np.asarray([-1, 1], dtype=np.int64), size=active)
    weights[indices] = magnitudes * signs
    if not np.any(weights):
        raise ArithmeticError("projeção degenerada")
    return weights


def _rank_codes(scores: np.ndarray, outputs: int) -> np.ndarray:
    histories = len(scores)
    order = np.lexsort((np.arange(histories, dtype=np.int64), scores))
    ranks = np.empty(histories, dtype=np.int64)
    ranks[order] = np.arange(histories, dtype=np.int64)
    return np.minimum(outputs - 1, (ranks * outputs) // histories)


def build_candidate_kernel(
    features: np.ndarray,
    candidate: int,
    seed: int,
    *,
    outputs: int = OUTPUTS,
    phases: int = PHASES,
) -> tuple[tuple[F, ...], ...]:
    histories, feature_count = features.shape
    counts = np.zeros((histories, outputs), dtype=np.int64)
    for phase in range(phases):
        weights = _projection_weights(feature_count, candidate, phase, seed)
        scores = features @ weights
        codes = _rank_codes(scores, outputs)
        counts[np.arange(histories), codes] += 1
    kernel = tuple(
        tuple(F(int(count), phases) for count in row)
        for row in counts
    )
    if any(sum(row, F(0)) != 1 for row in kernel):
        raise ArithmeticError("kernel experimental não estocástico")
    return kernel


def build_candidate_catalog(
    dataset: DatasetSpec,
    representations: int = REPRESENTATIONS,
) -> tuple[tuple[tuple[F, ...], ...], ...]:
    kernels = tuple(
        build_candidate_kernel(
            dataset.features,
            candidate,
            dataset.seed,
        )
        for candidate in range(representations)
    )
    if len(set(kernels)) != representations:
        raise ArithmeticError("catálogo contém kernels duplicados")
    return kernels


def solve_summary(
    kernel: Sequence[Sequence[F]],
    targets: Sequence[F],
) -> dict[str, Any]:
    """Resolve uma PL esparsa e reavalia suas testemunhas racionalmente."""

    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    rational_kernel = tuple(tuple(F(value) for value in row) for row in kernel)
    rational_targets = tuple(F(value) for value in targets)
    histories = len(rational_targets)
    outputs = len(rational_kernel[0])
    low, high = min(rational_targets), max(rational_targets)
    distances = histories * outputs
    variable_count = outputs + distances + 1
    t_index = variable_count - 1
    row_indices: list[int] = []
    column_indices: list[int] = []
    coefficients: list[float] = []
    bounds: list[float] = []

    def add(entries: Sequence[tuple[int, float]], bound: float) -> None:
        row = len(bounds)
        bounds.append(bound)
        for column, value in entries:
            if value:
                row_indices.append(row)
                column_indices.append(column)
                coefficients.append(value)

    for index in range(histories):
        for output in range(outputs):
            distance_index = outputs + index * outputs + output
            add(
                ((output, 1.0), (distance_index, -1.0)),
                float(rational_targets[index]),
            )
            add(
                ((output, -1.0), (distance_index, -1.0)),
                -float(rational_targets[index]),
            )
        add(
            tuple(
                (
                    outputs + index * outputs + output,
                    float(rational_kernel[index][output]),
                )
                for output in range(outputs)
            )
            + ((t_index, -1.0),),
            0.0,
        )

    objective = np.zeros(variable_count)
    objective[t_index] = 1.0
    result = linprog(
        objective,
        A_ub=coo_matrix(
            (coefficients, (row_indices, column_indices)),
            shape=(len(bounds), variable_count),
        ).tocsr(),
        b_ub=np.asarray(bounds),
        bounds=(
            [(float(low), float(high))] * outputs
            + [(0.0, None)] * distances
            + [(0.0, None)]
        ),
        method="highs",
    )
    if not result.success:
        raise ArithmeticError(f"PL externa falhou: {result.message}")

    decoder = tuple(
        F(float(value)).limit_denominator(10**9)
        for value in result.x[:outputs]
    )
    raw_prior = [
        max(
            F(0),
            F(float(-value)).limit_denominator(10**9),
        )
        for value in (
            result.ineqlin.marginals[
                index * (2 * outputs + 1) + 2 * outputs
            ]
            for index in range(histories)
        )
    ]
    total = sum(raw_prior, F(0))
    if total == 0:
        raise ArithmeticError("PL não forneceu prior dual")
    prior = tuple(value / total for value in raw_prior)
    exact_dual = dual_bayes_certificate(
        rational_kernel,
        rational_targets,
        prior,
    )
    exact_primal = primal_risk(
        rational_kernel,
        rational_targets,
        decoder,
    )
    lower = exact_dual["value"]
    upper = exact_primal["value"]
    if lower > upper:
        raise ArithmeticError("intervalo minimax racional inválido")
    return {
        "lower": lower,
        "upper": upper,
        "gap": upper - lower,
        "prior": prior,
        "decoder": decoder,
        "method": "sparse_highs_with_rational_recheck",
    }


def evaluate_bank(
    kernel: Sequence[Sequence[F]],
    targets: Sequence[F],
    priors: Sequence[Sequence[F]],
) -> tuple[F, int]:
    values = [
        dual_bayes_certificate(kernel, targets, prior)["value"]
        for prior in priors
    ]
    return max(values), len(values)


def solve_all(
    kernels: Sequence[Sequence[Sequence[F]]],
    targets: Sequence[F],
) -> tuple[dict[str, Any], ...]:
    return tuple(solve_summary(kernel, targets) for kernel in kernels)


def screen_catalog(
    kernels: Sequence[Sequence[Sequence[F]]],
    targets: Sequence[F],
    *,
    bank_size: int = BANK_SIZE,
) -> dict[str, Any]:
    if not 1 <= bank_size < len(kernels):
        raise ValueError("tamanho do banco incompatível")
    solved: dict[int, dict[str, Any]] = {
        index: solve_summary(kernels[index], targets)
        for index in range(bank_size)
    }
    priors = tuple(solved[index]["prior"] for index in range(bank_size))
    incumbent = min(result["upper"] for result in solved.values())
    eliminated: list[int] = []
    lower_bounds: dict[int, F] = {}
    screening_trace: list[dict[str, Any]] = []
    checks = 0
    for index in range(bank_size, len(kernels)):
        lower, evaluations = evaluate_bank(kernels[index], targets, priors)
        lower_bounds[index] = lower
        checks += evaluations
        incumbent_before = incumbent
        decision = bilateral_decision(lower, incumbent, incumbent)
        if decision is BilateralDecision.DISCARD:
            eliminated.append(index)
            screening_trace.append({
                "candidate": index,
                "lower": lower,
                "incumbent_before": incumbent_before,
                "decision": decision.value,
                "incumbent_after": incumbent,
            })
            continue
        result = solve_summary(kernels[index], targets)
        solved[index] = result
        incumbent = min(incumbent, result["upper"])
        screening_trace.append({
            "candidate": index,
            "lower": lower,
            "incumbent_before": incumbent_before,
            "decision": decision.value,
            "solved_lower": result["lower"],
            "solved_upper": result["upper"],
            "incumbent_after": incumbent,
        })
    survivors = tuple(solved)
    scheduler_gap = global_bilateral_gap(
        survivors,
        lambda candidate: solved[candidate]["lower"],
        lambda candidate: solved[candidate]["upper"],
    )
    if scheduler_gap is None:
        raise ArithmeticError("catálogo sobrevivente vazio")
    scheduler_choice = certified_scheduler_choice(
        survivors,
        lambda candidate: solved[candidate]["lower"],
        lambda candidate: solved[candidate]["upper"],
        scheduler_gap,
    )
    if scheduler_choice is None:
        raise ArithmeticError("escalonador rejeitou o próprio gap global")
    return {
        "eliminated": tuple(eliminated),
        "solved": solved,
        "bank_priors": priors,
        "bank_size": bank_size,
        "screening_checks": checks,
        "lower_bounds": lower_bounds,
        "best_upper": incumbent,
        "screening_trace": tuple(screening_trace),
        "scheduler_gap": scheduler_gap,
        "scheduler_choice": scheduler_choice,
    }


def _timed(callable_: Any, repeats: int) -> tuple[list[int], list[Any]]:
    elapsed: list[int] = []
    outputs: list[Any] = []
    for _ in range(repeats):
        started = time.perf_counter_ns()
        outputs.append(callable_())
        elapsed.append(time.perf_counter_ns() - started)
    return elapsed, outputs


def _fraction_text(value: F) -> str:
    return str(value.numerator) if value.denominator == 1 else str(value)


def _summary_result(result: dict[str, Any]) -> dict[str, Any]:
    return {
        "lower": _fraction_text(result["lower"]),
        "upper": _fraction_text(result["upper"]),
        "gap": _fraction_text(result["gap"]),
        "prior": [_fraction_text(value) for value in result["prior"]],
        "method": result["method"],
    }


def run_dataset_benchmark(
    dataset: DatasetSpec,
    *,
    representations: int = REPRESENTATIONS,
    repeats: int = TIMING_REPEATS,
) -> dict[str, Any]:
    kernels = build_candidate_catalog(dataset, representations)
    baseline_reference = solve_all(kernels, dataset.targets)
    screening_reference = screen_catalog(kernels, dataset.targets)

    baseline_best = min(result["upper"] for result in baseline_reference)
    if screening_reference["best_upper"] != baseline_best:
        raise ArithmeticError("triagem não preservou a melhor cota superior")
    for index in screening_reference["eliminated"]:
        lower = screening_reference["lower_bounds"][index]
        if lower < baseline_best:
            raise ArithmeticError("descarte sem certificado suficiente")

    baseline_times, baseline_runs = _timed(
        lambda: solve_all(kernels, dataset.targets),
        repeats,
    )
    screening_times, screening_runs = _timed(
        lambda: screen_catalog(kernels, dataset.targets),
        repeats,
    )
    expected_eliminated = screening_reference["eliminated"]
    if any(run["eliminated"] != expected_eliminated for run in screening_runs):
        raise ArithmeticError("decisões de triagem não determinísticas")
    if any(
        run["screening_trace"] != screening_reference["screening_trace"]
        for run in screening_runs
    ):
        raise ArithmeticError("traço do escalonador não determinístico")
    if screening_reference["scheduler_choice"] not in screening_reference["solved"]:
        raise ArithmeticError("escalonador escolheu candidata não sobrevivente")
    if (
        screening_reference["solved"][screening_reference["scheduler_choice"]]["upper"]
        != screening_reference["best_upper"]
    ):
        raise ArithmeticError("escalonador não escolheu a menor cota superior")
    if any(
        min(result["upper"] for result in run) != baseline_best
        for run in baseline_runs
    ):
        raise ArithmeticError("baseline não determinística")

    baseline_median = int(statistics.median(baseline_times))
    screening_median = int(statistics.median(screening_times))
    catalog_lower = min(result["lower"] for result in baseline_reference)
    catalog_upper = baseline_best
    eliminated = len(expected_eliminated)
    solved_count = representations - eliminated
    import sklearn
    import scipy

    return {
        "name": dataset.name,
        "source": dataset.source,
        "source_seed": dataset.seed,
        "histories": len(dataset.targets),
        "features": int(dataset.features.shape[1]),
        "representations": representations,
        "outputs": OUTPUTS,
        "stochastic_phases": PHASES,
        "bank_size": BANK_SIZE,
        "selected_indices": list(dataset.selected_indices),
        "feature_sha256": _array_sha256(dataset.features),
        "target_sha256": hashlib.sha256(
            json.dumps(
                [_fraction_text(value) for value in dataset.targets],
                separators=(",", ":"),
            ).encode("utf-8")
        ).hexdigest(),
        "kernel_catalog_sha256": hashlib.sha256(
            repr(kernels).encode("utf-8")
        ).hexdigest(),
        "eliminated": eliminated,
        "solved_globally": solved_count,
        "false_discards": 0,
        "best_upper_preserved": True,
        "best_upper": _fraction_text(catalog_upper),
        "catalog_lower": _fraction_text(catalog_lower),
        "catalog_upper": _fraction_text(catalog_upper),
        "catalog_gap": _fraction_text(catalog_upper - catalog_lower),
        "exact_candidate_certificates": sum(
            result["gap"] == 0 for result in baseline_reference
        ),
        "screening_checks": screening_reference["screening_checks"],
        "scheduler_choice": screening_reference["scheduler_choice"],
        "scheduler_gap": _fraction_text(screening_reference["scheduler_gap"]),
        "scheduler_trace": [
            {
                key: _fraction_text(value) if isinstance(value, F) else value
                for key, value in entry.items()
            }
            for entry in screening_reference["screening_trace"]
        ],
        "baseline_timing_ns": baseline_times,
        "screening_timing_ns": screening_times,
        "baseline_median_ns": baseline_median,
        "screening_median_ns": screening_median,
        "time_saved_fraction": 1 - screening_median / baseline_median,
        "candidate_intervals": [
            {
                "candidate": index,
                **_summary_result(result),
                "discarded": index in expected_eliminated,
                "bank_lower_bound": (
                    _fraction_text(screening_reference["lower_bounds"][index])
                    if index in screening_reference["lower_bounds"]
                    else None
                ),
            }
            for index, result in enumerate(baseline_reference)
        ],
        "software": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "scikit_learn": sklearn.__version__,
        },
    }


def serialize_payload(payload: dict[str, Any]) -> str:
    return json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
