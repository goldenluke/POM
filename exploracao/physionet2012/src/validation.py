"""Kernel empírico e auditoria POM em blocos de registros reais."""

from __future__ import annotations

import random
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import sqrt
from pathlib import Path
from statistics import mean, median
from typing import Any

from .loader import ChallengeRecord, Observation


DEFAULT_PARAMETERS = ("HR", "NISysABP", "RespRate", "Temp", "Creatinine", "BUN", "Urine")
DEFAULT_QUANTIZATION = {
    "HR": 5.0,
    "NISysABP": 10.0,
    "RespRate": 2.0,
    "Temp": 0.5,
    "Creatinine": 0.1,
    "BUN": 5.0,
    "Urine": 100.0,
}

SENSITIVITY_SCENARIOS = {
    "base_24h": (24.0, DEFAULT_PARAMETERS),
    "base_6h": (6.0, DEFAULT_PARAMETERS),
    "vitals_24h": (24.0, ("HR", "NISysABP", "RespRate", "Temp")),
    "renal_24h": (24.0, ("Creatinine", "BUN", "Urine")),
}

SAMPLING_SCHEMES = (
    "simple_random",
    "stratified",
    "disjoint_stratified",
    "legacy_balanced",
)


def _hybrid_recovery(*args: Any, **kwargs: Any) -> dict[str, Any]:
    """Carrega o solucionador do projeto apenas quando a auditoria original é usada."""
    code_root = Path(__file__).resolve().parents[2] / "codigo"
    if str(code_root) not in sys.path:
        sys.path.insert(0, str(code_root))
    from EMAR_SB_v4 import hybrid_recovery

    return hybrid_recovery(*args, **kwargs)


def _state(observation: Observation, quantization: dict[str, float]) -> tuple[str, int]:
    step = quantization[observation.parameter]
    return observation.parameter, int(round(observation.value / step))


def _window(record: ChallengeRecord, input_hours: float, parameters: tuple[str, ...]) -> list[Observation]:
    limit = int(round(60 * input_hours))
    allowed = set(parameters)
    if limit <= 0:
        raise ValueError("input_hours produz uma janela temporal vazia")
    if record.window_alignment == "leading":
        return [
            observation for observation in record.observations
            if 0 <= observation.minutes < limit and observation.parameter in allowed
        ]
    if record.window_alignment == "trailing":
        eligible = [observation for observation in record.observations if observation.parameter in allowed]
        if not eligible:
            return []
        endpoint = max(observation.minutes for observation in eligible)
        return [
            observation for observation in eligible
            if endpoint - limit < observation.minutes <= endpoint
        ]
    raise ValueError(f"alinhamento temporal desconhecido: {record.window_alignment}")


def build_empirical_kernel(
    records: list[ChallengeRecord],
    mode: str,
    input_hours: float = 24.0,
    parameters: tuple[str, ...] = DEFAULT_PARAMETERS,
    quantization: dict[str, float] | None = None,
) -> tuple[list[list[F]], list[tuple[str, int]], dict[str, Any]]:
    """Constrói K diretamente de observações reais, sem ruído sintético.

    ``uniform_observation`` amostra uniformemente uma observação válida da janela;
    ``last_observation`` escolhe a observação válida mais recente e é o controle
    determinístico. Repetições observadas contam como massa empírica.
    """
    if mode not in {"uniform_observation", "last_observation"}:
        raise ValueError(f"modo desconhecido: {mode}")
    quantization = dict(DEFAULT_QUANTIZATION if quantization is None else quantization)
    states_by_record: list[list[tuple[str, int]]] = []
    usable: list[ChallengeRecord] = []
    skipped = 0
    for record in records:
        observations = _window(record, input_hours, parameters)
        if not observations:
            skipped += 1
            continue
        if mode == "last_observation":
            states = [_state(max(observations, key=lambda observation: observation.minutes), quantization)]
        else:
            states = [_state(observation, quantization) for observation in observations]
        states_by_record.append(states)
        usable.append(record)
    alphabet = sorted({state for states in states_by_record for state in states})
    if not alphabet:
        raise ValueError("nenhum estado empírico disponível")
    kernel = []
    for states in states_by_record:
        counts = Counter(states)
        denominator = len(states)
        row = [F(counts.get(state, 0), denominator) for state in alphabet]
        if sum(row, F(0)) != 1:
            raise ArithmeticError("linha empírica não soma 1")
        kernel.append(row)
    metadata = {
        "mode": mode,
        "input_hours": input_hours,
        "parameters": list(parameters),
        "quantization": quantization,
        "histories": len(usable),
        "skipped_without_observation": skipped,
        "states": len(alphabet),
        "kernel_origin": "frequências dos estados quantizados realmente observados na janela",
    }
    return kernel, alphabet, {**metadata, "records": usable}


def _risk(result: dict[str, Any]) -> dict[str, Any]:
    return {
        "lower": float(result["lower"]),
        "upper": float(result["upper"]),
        "lower_exact": str(result["lower"]),
        "upper_exact": str(result["upper"]),
        "gap_exact": str(result["gap"]),
        "optimal": bool(result.get("optimal", False)),
        "method": result.get("method"),
    }


def _block_analysis(
    records: list[ChallengeRecord],
    mode: str,
    input_hours: float,
    parameters: tuple[str, ...],
    quantization: dict[str, float],
    target_override: list[int] | tuple[int, ...] | None = None,
) -> dict[str, Any]:
    kernel, alphabet, metadata = build_empirical_kernel(records, mode, input_hours, parameters, quantization)
    usable = metadata.pop("records")
    original_outcomes = [record.outcome for record in usable]
    if target_override is None:
        outcomes = original_outcomes
    else:
        outcomes = [int(value) for value in target_override]
        if len(outcomes) != len(usable) or any(value not in (0, 1) for value in outcomes):
            raise ValueError("target_override precisa ter um rótulo binário por histórico utilizável")
    targets = [F(value) for value in outcomes]
    identifiers = [record.record_id for record in usable]
    scales = [F(1)] * len(targets)
    full = _hybrid_recovery(kernel, targets, scales)
    pair_results = []
    for left, right in combinations(range(len(targets)), 2):
        result = _hybrid_recovery([kernel[left], kernel[right]], [targets[left], targets[right]], [F(1), F(1)])
        pair_results.append((left, right, result))
    if not pair_results:
        raise ValueError("bloco precisa conter ao menos dois históricos")
    pair_upper = max(pair_results, key=lambda item: (item[2]["upper"], item[2]["lower"]))
    pair_lower = max(pair_results, key=lambda item: (item[2]["lower"], item[2]["upper"]))
    delta_lower = full["lower"] - pair_upper[2]["upper"]
    delta_upper = full["upper"] - pair_lower[2]["lower"]
    if delta_lower > 0:
        status = "collective_excess_certified"
    elif delta_upper <= 0:
        status = "no_collective_excess_certified"
    else:
        status = "inconclusive_between_bounds"
    return {
        **metadata,
        "mode": mode,
        "record_ids": identifiers,
        "outcomes": outcomes,
        "original_outcomes": original_outcomes,
        "target_assignment": "observed" if target_override is None else "permuted_within_block",
        "outcome_prevalence": mean(outcomes),
        "global": _risk(full),
        "pair_max_upper": _risk(pair_upper[2]),
        "pair_max_upper_record_ids": [identifiers[pair_upper[0]], identifiers[pair_upper[1]]],
        "pair_max_lower": _risk(pair_lower[2]),
        "pair_max_lower_record_ids": [identifiers[pair_lower[0]], identifiers[pair_lower[1]]],
        "delta_lower_exact": str(delta_lower),
        "delta_upper_exact": str(delta_upper),
        "collective_status": status,
        "decoder_state_count": len(alphabet),
    }


def _fixed_kernel_target_analyzer(
    records: list[ChallengeRecord],
    mode: str,
    input_hours: float,
    parameters: tuple[str, ...],
    quantization: dict[str, float],
) -> tuple[list[int], list[int], Any]:
    """Prepara análise repetida de alvos sem recalcular kernels ou pares.

    Sob perda absoluta binária, trocar simultaneamente 0 por 1 e 1 por 0 em um
    par preserva o risco pela transformação ``a -> 1-a``. Pares com rótulos
    iguais têm risco zero. Portanto, cada risco pareado com rótulos opostos é
    resolvido uma única vez e reutilizado nas permutações do mesmo bloco.
    """
    kernel, _, metadata = build_empirical_kernel(
        records, mode, input_hours, parameters, quantization,
    )
    usable = metadata["records"]
    identifiers = [record.record_id for record in usable]
    observed = [record.outcome for record in usable]
    scales = [F(1)] * len(kernel)
    full_cache: dict[tuple[int, ...], dict[str, Any]] = {}
    pair_cache = {
        (left, right): _hybrid_recovery(
            [kernel[left], kernel[right]], [F(0), F(1)], [F(1), F(1)],
        )
        for left, right in combinations(range(len(kernel)), 2)
    }

    def analyze(assignment: tuple[int, ...] | list[int]) -> dict[str, Any]:
        outcomes = [int(value) for value in assignment]
        if len(outcomes) != len(kernel) or any(value not in (0, 1) for value in outcomes):
            raise ValueError("atribuição binária incompatível com o kernel fixo")
        assignment_tuple = tuple(outcomes)
        complement = tuple(1 - value for value in assignment_tuple)
        canonical = min(assignment_tuple, complement)
        if canonical not in full_cache:
            full_cache[canonical] = _hybrid_recovery(
                kernel, [F(value) for value in canonical], scales,
            )
        full = full_cache[canonical]
        opposite = [
            result for (left, right), result in pair_cache.items()
            if outcomes[left] != outcomes[right]
        ]
        if not opposite:
            pair_lower = pair_upper = F(0)
        else:
            pair_lower = max(result["lower"] for result in opposite)
            pair_upper = max(result["upper"] for result in opposite)
        delta_lower = full["lower"] - pair_upper
        delta_upper = full["upper"] - pair_lower
        if delta_lower > 0:
            status = "collective_excess_certified"
        elif delta_upper <= 0:
            status = "no_collective_excess_certified"
        else:
            status = "inconclusive_between_bounds"
        return {
            "delta_lower_exact": str(delta_lower),
            "delta_upper_exact": str(delta_upper),
            "collective_status": status,
        }

    return identifiers, observed, analyze


def _summary(rows: list[dict[str, Any]]) -> dict[str, Any]:
    exact = [row for row in rows if row["collective_status"] != "inconclusive_between_bounds"]
    exact_global = [row for row in rows if row["global"]["gap_exact"] == "0"]
    deltas = [float(F(row["delta_lower_exact"])) for row in rows]
    return {
        "blocks": len(rows),
        "status_counts": {status: sum(row["collective_status"] == status for row in rows) for status in ("collective_excess_certified", "no_collective_excess_certified", "inconclusive_between_bounds")},
        "certified_collective_fraction": sum(row["collective_status"] == "collective_excess_certified" for row in rows) / len(rows) if rows else None,
        "exactly_classified_fraction": len(exact) / len(rows) if rows else None,
        "global_optimal_fraction": len(exact_global) / len(rows) if rows else None,
        "delta_lower_median": median(deltas) if deltas else None,
        "delta_lower_mean": mean(deltas) if deltas else None,
        "delta_lower_min": min(deltas) if deltas else None,
        "delta_lower_max": max(deltas) if deltas else None,
    }


def _delta_summary(rows: list[dict[str, Any]]) -> dict[str, Any]:
    """Resume a estatística de permutação sem converter os valores exatos em texto."""
    deltas = [float(F(row["delta_lower_exact"])) for row in rows]
    statuses = [row["collective_status"] for row in rows]
    return {
        "assignments": len(rows),
        "certified_collective": sum(status == "collective_excess_certified" for status in statuses),
        "certified_collective_fraction": (
            sum(status == "collective_excess_certified" for status in statuses) / len(rows)
            if rows else None
        ),
        "mean_delta_lower": mean(deltas) if deltas else None,
        "median_delta_lower": median(deltas) if deltas else None,
        "min_delta_lower": min(deltas) if deltas else None,
        "max_delta_lower": max(deltas) if deltas else None,
    }


def _label_assignments(
    observed: list[int],
    rng: random.Random,
    requested: int | None,
) -> list[tuple[int, ...]]:
    """Gera atribuições distintas mantendo o número de rótulos positivos.

    O rótulo observado é retirado da distribuição nula. Quando ``requested`` é
    ``None`` ou excede o número disponível, todas as atribuições distintas são
    avaliadas. Isso torna o caso usual de oito históricos e quatro óbitos um teste
    exato sobre as 69 permutações nulas restantes.
    """
    n = len(observed)
    one_positions = sum(observed)
    all_assignments: list[tuple[int, ...]] = []
    for positions in combinations(range(n), one_positions):
        assignment = [0] * n
        for position in positions:
            assignment[position] = 1
        candidate = tuple(assignment)
        if candidate != tuple(observed):
            all_assignments.append(candidate)
    if requested is None or requested >= len(all_assignments):
        return all_assignments
    if requested < 1:
        return []
    return rng.sample(all_assignments, requested)


def _sampling_metadata(blocks: list[list[ChallengeRecord]], replacements: int = 0) -> dict[str, Any]:
    ids = [record.record_id for block in blocks for record in block]
    counts = Counter(ids)
    return {
        "blocks_returned": len(blocks),
        "positions": len(ids),
        "unique_records": len(counts),
        "reused_records": sum(count > 1 for count in counts.values()),
        "max_block_occurrences": max(counts.values(), default=0),
        "homogeneous_blocks": sum(len({record.outcome for record in block}) < 2 for block in blocks),
        "replacement_count": replacements,
    }


def _make_blocks(
    eligible: list[ChallengeRecord],
    n_blocks: int,
    block_size: int,
    seed: int,
    sampling_scheme: str,
) -> tuple[list[list[ChallengeRecord]], dict[str, Any]]:
    """Cria blocos sem alterar silenciosamente os desfechos.

    ``simple_random`` permite reutilização entre blocos, mas não dentro de cada
    bloco. ``stratified`` amostra metade de cada desfecho em cada bloco e pode
    reutilizar registros entre blocos. ``disjoint_stratified`` particiona os
    registros por desfecho e não reutiliza nenhum registro. ``legacy_balanced``
    reproduz explicitamente a regra histórica de substituição, apenas para
    quantificar o seu efeito; não deve ser usado como análise confirmatória.
    """
    if sampling_scheme not in SAMPLING_SCHEMES:
        raise ValueError(f"esquema de amostragem desconhecido: {sampling_scheme}")
    if block_size < 2:
        raise ValueError("block_size precisa ser pelo menos 2")
    rng = random.Random(seed)
    zeros = [record for record in eligible if record.outcome == 0]
    ones = [record for record in eligible if record.outcome == 1]
    blocks: list[list[ChallengeRecord]] = []
    replacements = 0

    if sampling_scheme == "simple_random":
        for _ in range(n_blocks):
            blocks.append(rng.sample(eligible, block_size))
    elif sampling_scheme in {"stratified", "disjoint_stratified", "legacy_balanced"}:
        if sampling_scheme == "legacy_balanced":
            for _ in range(n_blocks):
                block = rng.sample(eligible, block_size)
                if len({record.outcome for record in block}) < 2:
                    replacement = next((record for record in eligible if record.outcome != block[0].outcome), None)
                    if replacement is not None:
                        block[-1] = replacement
                        replacements += 1
                blocks.append(block)
        else:
            n_zero = block_size // 2
            n_one = block_size - n_zero
            if len(zeros) < n_zero or len(ones) < n_one:
                raise ValueError("não há registros suficientes em ambos os estratos")
            if sampling_scheme == "stratified":
                for _ in range(n_blocks):
                    blocks.append(rng.sample(zeros, n_zero) + rng.sample(ones, n_one))
            else:
                rng.shuffle(zeros)
                rng.shuffle(ones)
                capacity = min(len(zeros) // n_zero, len(ones) // n_one)
                if n_blocks > capacity:
                    raise ValueError(f"blocos disjuntos insuficientes: capacidade {capacity}, solicitados {n_blocks}")
                for index in range(n_blocks):
                    left = index * n_zero
                    right = index * n_one
                    blocks.append(zeros[left:left + n_zero] + ones[right:right + n_one])
    for block in blocks:
        block.sort(key=lambda record: record.record_id)
    return blocks, _sampling_metadata(blocks, replacements)


def run_validation(
    records: list[ChallengeRecord],
    n_blocks: int = 20,
    block_size: int = 8,
    seed: int = 20261210,
    input_hours: float = 24.0,
    parameters: tuple[str, ...] = DEFAULT_PARAMETERS,
    quantization: dict[str, float] | None = None,
    sampling_scheme: str = "stratified",
    dataset_name: str = "PhysioNet/CinC Challenge 2012 — set A",
    target_name: str = "In-hospital_death",
) -> dict[str, Any]:
    """Compara os protocolos nos mesmos blocos, com amostragem declarada."""
    quantization = dict(DEFAULT_QUANTIZATION if quantization is None else quantization)
    eligible = [record for record in records if _window(record, input_hours, parameters)]
    if len(eligible) < block_size:
        raise ValueError("poucos registros com observações na janela")
    blocks, sampling = _make_blocks(eligible, n_blocks, block_size, seed, sampling_scheme)
    results = {"uniform_observation": [], "last_observation": []}
    for block in blocks:
        for mode in results:
            results[mode].append(_block_analysis(block, mode, input_hours, parameters, quantization))
    return {
        "dataset": dataset_name,
        "target": target_name,
        "protocol": {
            "input_window_hours": input_hours,
            "block_size": block_size,
            "n_blocks": n_blocks,
            "seed": seed,
            "sampling_scheme": sampling_scheme,
            **sampling,
            "parameters": list(parameters),
            "quantization": quantization,
            "stochastic_kernel": "seleção uniforme entre observações reais válidas na janela",
            "deterministic_control": "última observação real válida na janela",
        },
        "records_available": len(records),
        "records_eligible": len(eligible),
        "modes": {mode: {"summary": _summary(rows), "blocks": rows} for mode, rows in results.items()},
        "interpretation": "resultado por blocos amostrados; não é uma estimativa populacional nem uma validação clínica",
    }


def run_permutation_test(
    records: list[ChallengeRecord],
    n_blocks: int = 20,
    block_size: int = 8,
    seed: int = 20261210,
    input_hours: float = 24.0,
    parameters: tuple[str, ...] = DEFAULT_PARAMETERS,
    quantization: dict[str, float] | None = None,
    sampling_scheme: str = "stratified",
    permutation_count: int | None = None,
    modes: tuple[str, ...] = ("uniform_observation", "last_observation"),
    dataset_name: str = "PhysioNet/CinC Challenge 2012 — set A",
    target_name: str = "In-hospital_death",
) -> dict[str, Any]:
    """Permuta os desfechos dentro dos mesmos blocos, mantendo os kernels.

    Os blocos são sorteados uma única vez. Em seguida, para cada bloco, o kernel
    é reconstruído deterministicamente a partir dos mesmos registros e somente os
    rótulos binários são trocados. O rótulo observado não pertence à distribuição
    nula; com oito históricos e quatro rótulos positivos, as 69 atribuições nulas
    são avaliadas exatamente quando ``permutation_count`` não é limitado.
    """
    unknown_modes = set(modes) - {"uniform_observation", "last_observation"}
    if unknown_modes:
        raise ValueError(f"modos desconhecidos no teste de permutação: {sorted(unknown_modes)}")
    if permutation_count is not None and permutation_count < 0:
        raise ValueError("permutation_count não pode ser negativo")
    quantization = dict(DEFAULT_QUANTIZATION if quantization is None else quantization)
    eligible = [record for record in records if _window(record, input_hours, parameters)]
    if len(eligible) < block_size:
        raise ValueError("poucos registros com observações na janela")
    blocks, sampling = _make_blocks(eligible, n_blocks, block_size, seed, sampling_scheme)
    rng = random.Random(seed + 1)
    mode_results: dict[str, Any] = {}

    for mode in modes:
        observed_rows: list[dict[str, Any]] = []
        null_rows: list[dict[str, Any]] = []
        block_summaries: list[dict[str, Any]] = []
        for block_index, block in enumerate(blocks):
            identifiers, observed_outcomes, analyze = _fixed_kernel_target_analyzer(
                block, mode, input_hours, parameters, quantization,
            )
            observed = analyze(observed_outcomes)
            observed_rows.append({
                "block": block_index,
                "record_ids": identifiers,
                "outcomes": observed_outcomes,
                "delta_lower_exact": observed["delta_lower_exact"],
                "delta_upper_exact": observed["delta_upper_exact"],
                "delta_lower": float(F(observed["delta_lower_exact"])),
                "collective_status": observed["collective_status"],
            })
            assignments = _label_assignments(observed_outcomes, rng, permutation_count)
            block_null_rows: list[dict[str, Any]] = []
            for permutation_index, assignment in enumerate(assignments):
                analysis = analyze(assignment)
                row = {
                    "block": block_index,
                    "permutation": permutation_index,
                    "record_ids": identifiers,
                    "outcomes": list(assignment),
                    "delta_lower_exact": analysis["delta_lower_exact"],
                    "delta_upper_exact": analysis["delta_upper_exact"],
                    "delta_lower": float(F(analysis["delta_lower_exact"])),
                    "collective_status": analysis["collective_status"],
                }
                block_null_rows.append(row)
                null_rows.append(row)
            observed_delta = F(observed["delta_lower_exact"])
            null_deltas = [F(row["delta_lower_exact"]) for row in block_null_rows]
            at_least_as_large = sum(delta >= observed_delta for delta in null_deltas)
            at_most_as_large = sum(delta <= observed_delta for delta in null_deltas)
            p_upper = (
                (1 + at_least_as_large) / (1 + len(null_deltas))
                if null_deltas else None
            )
            p_lower = (
                (1 + at_most_as_large) / (1 + len(null_deltas))
                if null_deltas else None
            )
            p_two_sided = (
                min(1.0, 2.0 * min(p_upper, p_lower))
                if p_upper is not None and p_lower is not None else None
            )
            null_delta_values = [float(value) for value in null_deltas]
            null_mean = mean(null_delta_values) if null_delta_values else None
            null_variance = (
                mean((value - null_mean) ** 2 for value in null_delta_values)
                if null_delta_values else None
            )
            null_sd = sqrt(null_variance) if null_variance is not None else None
            e_pom = float(observed_delta) - null_mean if null_mean is not None else None
            z_pom = (
                e_pom / null_sd
                if e_pom is not None and null_sd is not None and null_sd > 0 else None
            )
            all_deltas = [float(observed_delta), *null_delta_values]
            all_mean = mean(all_deltas) if all_deltas else None
            observed_distance = abs(float(observed_delta) - all_mean) if all_mean is not None else None
            p_two_sided_centered = (
                sum(abs(delta - all_mean) >= observed_distance for delta in all_deltas) / len(all_deltas)
                if all_mean is not None and observed_distance is not None else None
            )

            assignment_rows = {
                tuple(row["outcomes"]): row
                for row in [observed_rows[-1], *block_null_rows]
            }
            complement_pairs = []
            visited: set[tuple[int, ...]] = set()
            for assignment, row in assignment_rows.items():
                if assignment in visited:
                    continue
                complement = tuple(1 - value for value in assignment)
                if complement not in assignment_rows:
                    continue
                other = assignment_rows[complement]
                visited.update((assignment, complement))
                complement_pairs.append((row, other))
            lower_differences = [
                abs(F(left["delta_lower_exact"]) - F(right["delta_lower_exact"]))
                for left, right in complement_pairs
            ]
            upper_differences = [
                abs(F(left["delta_upper_exact"]) - F(right["delta_upper_exact"]))
                for left, right in complement_pairs
            ]
            status_mismatches = sum(
                left["collective_status"] != right["collective_status"]
                for left, right in complement_pairs
            )
            block_summaries.append({
                "block": block_index,
                "record_ids": identifiers,
                "observed_outcomes": observed_outcomes,
                "observed_delta_lower_exact": observed["delta_lower_exact"],
                "observed_delta_lower": float(observed_delta),
                "observed_status": observed["collective_status"],
                "null_assignments": len(block_null_rows),
                "null_certified_fraction": (
                    sum(row["collective_status"] == "collective_excess_certified" for row in block_null_rows)
                    / len(block_null_rows)
                    if block_null_rows else None
                ),
                "null_median_delta_lower": (
                    median(float(value) for value in null_deltas) if null_deltas else None
                ),
                "null_mean_delta_lower": null_mean,
                "null_variance_delta_lower": null_variance,
                "null_sd_delta_lower": null_sd,
                "e_pom_lower": e_pom,
                "z_pom_lower": z_pom,
                "observed_rank_descending": (
                    1 + at_least_as_large if null_deltas else None
                ),
                "permutation_p_upper": p_upper,
                "permutation_p_lower": p_lower,
                "permutation_p_two_sided_doubled_tail": p_two_sided,
                "permutation_p_two_sided_centered": p_two_sided_centered,
                "balanced_assignments_including_observed": len(assignment_rows),
                "partitions_modulo_global_complement": (
                    len(assignment_rows) // 2
                    if 2 * sum(observed_outcomes) == len(observed_outcomes)
                    and 2 * len(complement_pairs) == len(assignment_rows)
                    else None
                ),
                "minimum_attainable_one_sided_p_under_complement_symmetry": (
                    2 / len(assignment_rows)
                    if 2 * sum(observed_outcomes) == len(observed_outcomes)
                    and 2 * len(complement_pairs) == len(assignment_rows)
                    else None
                ),
                "complement_symmetry": {
                    "pairs_audited": len(complement_pairs),
                    "complete_for_all_assignments": 2 * len(complement_pairs) == len(assignment_rows),
                    "max_delta_lower_difference_exact": str(max(lower_differences, default=F(0))),
                    "max_delta_upper_difference_exact": str(max(upper_differences, default=F(0))),
                    "status_mismatches": status_mismatches,
                },
            })
        p_values = [row["permutation_p_upper"] for row in block_summaries if row["permutation_p_upper"] is not None]
        p_lower_values = [row["permutation_p_lower"] for row in block_summaries if row["permutation_p_lower"] is not None]
        p_two_sided_values = [row["permutation_p_two_sided_doubled_tail"] for row in block_summaries if row["permutation_p_two_sided_doubled_tail"] is not None]
        p_centered_values = [row["permutation_p_two_sided_centered"] for row in block_summaries if row["permutation_p_two_sided_centered"] is not None]
        e_pom_values = [row["e_pom_lower"] for row in block_summaries if row["e_pom_lower"] is not None]
        z_pom_values = [row["z_pom_lower"] for row in block_summaries if row["z_pom_lower"] is not None]
        observed_summary = _delta_summary(observed_rows)
        null_summary = _delta_summary(null_rows)
        mode_results[mode] = {
            "observed": observed_summary,
            "null": null_summary,
            "block_summaries": block_summaries,
            "observed_rows": observed_rows,
            "null_rows": null_rows,
            "median_permutation_p_upper": median(p_values) if p_values else None,
            "median_permutation_p_lower": median(p_lower_values) if p_lower_values else None,
            "median_permutation_p_two_sided_doubled_tail": median(p_two_sided_values) if p_two_sided_values else None,
            "median_permutation_p_two_sided_centered": median(p_centered_values) if p_centered_values else None,
            "mean_e_pom_lower": mean(e_pom_values) if e_pom_values else None,
            "median_e_pom_lower": median(e_pom_values) if e_pom_values else None,
            "median_z_pom_lower": median(z_pom_values) if z_pom_values else None,
            "blocks_e_pom_positive": sum(value > 0 for value in e_pom_values),
            "blocks_e_pom_zero": sum(value == 0 for value in e_pom_values),
            "blocks_e_pom_negative": sum(value < 0 for value in e_pom_values),
            "complement_symmetry": {
                "pairs_audited": sum(row["complement_symmetry"]["pairs_audited"] for row in block_summaries),
                "all_blocks_complete": all(row["complement_symmetry"]["complete_for_all_assignments"] for row in block_summaries),
                "max_delta_lower_difference_exact": str(max(
                    (F(row["complement_symmetry"]["max_delta_lower_difference_exact"]) for row in block_summaries),
                    default=F(0),
                )),
                "max_delta_upper_difference_exact": str(max(
                    (F(row["complement_symmetry"]["max_delta_upper_difference_exact"]) for row in block_summaries),
                    default=F(0),
                )),
                "status_mismatches": sum(row["complement_symmetry"]["status_mismatches"] for row in block_summaries),
            },
            "blocks_observed_above_null_median": sum(
                row["observed_delta_lower"] > row["null_median_delta_lower"]
                for row in block_summaries
                if row["null_median_delta_lower"] is not None
            ),
        }

    return {
        "dataset": dataset_name,
        "target": target_name,
        "records_available": len(records),
        "records_eligible": len(eligible),
        "protocol": {
            "input_window_hours": input_hours,
            "block_size": block_size,
            "n_blocks": n_blocks,
            "seed": seed,
            "permutation_seed": seed + 1,
            "sampling_scheme": sampling_scheme,
            "permutation_count_requested": permutation_count,
            "permutation_excludes_observed_assignment": True,
            "global_label_complement_symmetry_enforced": True,
            "target_preserving_rule": "mantém a quantidade de rótulos 1 em cada bloco",
            **sampling,
            "parameters": list(parameters),
            "quantization": quantization,
            "kernel_fixed_across_permutations": True,
        },
        "modes": mode_results,
        "interpretation": (
            "teste de especificidade do alvo por permutação dentro dos blocos; "
            "não é uma estimativa populacional, causal ou clínica"
        ),
    }


def run_disjoint_aggregate_permutation_test(
    records: list[ChallengeRecord],
    n_blocks: int = 20,
    block_size: int = 8,
    seed: int = 20261210,
    input_hours: float = 24.0,
    parameters: tuple[str, ...] = DEFAULT_PARAMETERS,
    quantization: dict[str, float] | None = None,
    monte_carlo_draws: int = 10_000,
    exact_joint_limit: int = 100_000,
    mode: str = "uniform_observation",
    dataset_name: str = "external dataset",
    target_name: str = "binary target",
) -> dict[str, Any]:
    """Teste agregado em blocos disjuntos com permutação conjunta dos alvos.

    Cada bloco preserva sua prevalência. Quando o produto dos números de
    atribuições cabe no limite declarado, a distribuição conjunta é enumerada;
    nos demais casos, sorteiam-se combinações independentes com semente fixa.
    A estatística agregada é a média de ``delta_lower`` entre blocos.
    """
    if n_blocks < 1 or monte_carlo_draws < 1 or exact_joint_limit < 1:
        raise ValueError("quantidades do teste agregado precisam ser positivas")
    if mode not in {"uniform_observation", "last_observation"}:
        raise ValueError(f"modo desconhecido: {mode}")
    quantization = dict(DEFAULT_QUANTIZATION if quantization is None else quantization)
    eligible = [record for record in records if _window(record, input_hours, parameters)]
    n_zero = block_size // 2
    n_one = block_size - n_zero
    capacity = min(
        sum(record.outcome == 0 for record in eligible) // n_zero,
        sum(record.outcome == 1 for record in eligible) // n_one,
    )
    blocks_requested = n_blocks
    n_blocks = min(n_blocks, capacity)
    if n_blocks < 1:
        raise ValueError("nenhum bloco disjunto estratificado disponível")
    blocks, sampling = _make_blocks(
        eligible, n_blocks, block_size, seed, "disjoint_stratified",
    )

    observed_deltas: list[F] = []
    assignment_deltas: list[list[F]] = []
    block_details: list[dict[str, Any]] = []
    for block_index, block in enumerate(blocks):
        identifiers, observed_outcomes, analyze = _fixed_kernel_target_analyzer(
            block, mode, input_hours, parameters, quantization,
        )
        assignments = [tuple(observed_outcomes), *_label_assignments(observed_outcomes, random.Random(seed), None)]
        rows = [(assignment, analyze(assignment)) for assignment in assignments]
        deltas = [F(result["delta_lower_exact"]) for _, result in rows]
        observed_delta = F(rows[0][1]["delta_lower_exact"])
        observed_deltas.append(observed_delta)
        assignment_deltas.append(deltas)
        block_details.append({
            "block": block_index,
            "record_ids": identifiers,
            "observed_outcomes": observed_outcomes,
            "observed_delta_lower_exact": str(observed_delta),
            "assignments": len(assignments),
            "partitions_modulo_global_complement": len(assignments) // 2,
            "assignment_delta_lower_exact": [str(value) for value in deltas],
        })

    # Os deltas individuais permanecem racionais exatos. A média conjunta usa
    # binary64 deliberadamente: somar frações heterogêneas de 20 blocos pode
    # produzir numerador e denominador com milhares de algarismos, embora a
    # média, os momentos e a distribuição de Monte Carlo são avaliados em ponto
    # flutuante. Quando a distribuição é enumerada, as comparações de cauda
    # permanecem racionais para preservar empates. O contrato numérico fica,
    # assim, explícito e serializável.
    observed_statistic = sum(float(value) for value in observed_deltas) / len(observed_deltas)
    joint_size = 1
    for values in assignment_deltas:
        joint_size *= len(values)
    exact = joint_size <= exact_joint_limit
    assignment_deltas_float = [[float(value) for value in values] for values in assignment_deltas]
    if exact:
        observed_statistic_exact = sum(observed_deltas, F(0)) / len(observed_deltas)
        randomized_exact = [
            sum(combination, F(0)) / len(combination)
            for combination in product(*assignment_deltas)
        ]
        observed_statistic = float(observed_statistic_exact)
        randomized = [float(value) for value in randomized_exact]
    else:
        rng = random.Random(seed + 2)
        randomized = [
            sum(rng.choice(values) for values in assignment_deltas_float) / len(assignment_deltas_float)
            for _ in range(monte_carlo_draws)
        ]
    null_mean = sum(randomized) / len(randomized)
    null_variance = sum((value - null_mean) ** 2 for value in randomized) / len(randomized)
    null_sd = sqrt(null_variance)
    e_pom = observed_statistic - null_mean
    z_pom = e_pom / null_sd if null_sd > 0 else None
    if exact:
        upper_count = sum(value >= observed_statistic_exact for value in randomized_exact)
        lower_count = sum(value <= observed_statistic_exact for value in randomized_exact)
        p_upper = upper_count / len(randomized)
        p_lower = lower_count / len(randomized)
    else:
        upper_count = sum(value >= observed_statistic for value in randomized)
        lower_count = sum(value <= observed_statistic for value in randomized)
        p_upper = (1 + upper_count) / (1 + len(randomized))
        p_lower = (1 + lower_count) / (1 + len(randomized))
    p_two_sided = min(1.0, 2.0 * min(p_upper, p_lower))

    return {
        "dataset": dataset_name,
        "target": target_name,
        "mode": mode,
        "protocol": {
            "sampling_scheme": "disjoint_stratified",
            "blocks_requested": blocks_requested,
            "blocks_used": n_blocks,
            "capacity_blocks": capacity,
            "block_size": block_size,
            "seed": seed,
            "joint_seed": seed + 2,
            "input_window_hours": input_hours,
            "parameters": list(parameters),
            "quantization": quantization,
            "statistic": "mean delta_lower across disjoint blocks",
            "aggregate_numeric_precision": (
                "exact rationals for block deltas and enumerated tail comparisons; "
                "IEEE 754 binary64 for means, moments, and Monte Carlo comparisons"
            ),
            "within_block_assignments_include_observed": True,
            "global_label_complement_symmetry_enforced": True,
            "joint_distribution": "exact" if exact else "Monte Carlo",
            "joint_assignment_space_size": str(joint_size),
            "joint_draws": len(randomized),
            "exact_joint_limit": exact_joint_limit,
            **sampling,
        },
        "observed_mean_delta_lower": observed_statistic,
        "null_mean_delta_lower": null_mean,
        "null_sd_delta_lower": null_sd,
        "e_pom_lower": e_pom,
        "z_pom_lower": z_pom,
        "permutation_p_upper": p_upper,
        "permutation_p_lower": p_lower,
        "permutation_p_two_sided_doubled_tail": p_two_sided,
        "block_details": block_details,
        "interpretation": (
            "teste agregado condicional aos blocos disjuntos; exige permutabilidade "
            "dos rótulos dentro de cada bloco e não elimina dependência residual por centro"
        ),
    }


def run_site_validation(
    records: list[ChallengeRecord],
    n_blocks_per_site: int = 10,
    block_size: int = 8,
    seed: int = 20261210,
    input_hours: float = 24.0,
    parameters: tuple[str, ...] = DEFAULT_PARAMETERS,
    quantization: dict[str, float] | None = None,
    dataset_name: str = "external dataset",
    target_name: str = "In-hospital_death",
) -> dict[str, Any]:
    """Replica o protocolo estratificado dentro de cada centro elegível.

    Nenhum parâmetro é ajustado por centro. Um centro é elegível somente quando
    possui observações na janela e casos suficientes nas duas classes para formar
    um bloco. As sementes são derivadas deterministicamente da ordem dos centros.
    """
    if n_blocks_per_site < 1:
        raise ValueError("n_blocks_per_site precisa ser positivo")
    quantization = dict(DEFAULT_QUANTIZATION if quantization is None else quantization)
    groups: dict[str, list[ChallengeRecord]] = {}
    for record in records:
        if record.site_id is None or not _window(record, input_hours, parameters):
            continue
        groups.setdefault(str(record.site_id), []).append(record)
    n_zero = block_size // 2
    n_one = block_size - n_zero
    sites: dict[str, Any] = {}
    excluded: dict[str, Any] = {}
    for offset, site in enumerate(sorted(groups)):
        site_records = groups[site]
        counts = Counter(record.outcome for record in site_records)
        if counts[0] < n_zero or counts[1] < n_one:
            excluded[site] = {
                "records": len(site_records),
                "outcome_counts": {"0": counts[0], "1": counts[1]},
                "reason": f"requires at least {n_zero} controls and {n_one} outcomes",
            }
            continue
        result = run_validation(
            site_records,
            n_blocks=n_blocks_per_site,
            block_size=block_size,
            seed=seed + offset,
            input_hours=input_hours,
            parameters=parameters,
            quantization=quantization,
            sampling_scheme="stratified",
            dataset_name=f"{dataset_name} — site {site}",
            target_name=target_name,
        )
        sites[site] = {
            "records": len(site_records),
            "outcome_counts": {"0": counts[0], "1": counts[1]},
            "seed": seed + offset,
            "protocol": result["protocol"],
            "modes": result["modes"],
        }
    uniform_fractions = [
        entry["modes"]["uniform_observation"]["summary"]["certified_collective_fraction"]
        for entry in sites.values()
    ]
    deterministic_certificates = sum(
        entry["modes"]["last_observation"]["summary"]["status_counts"]["collective_excess_certified"]
        for entry in sites.values()
    )
    return {
        "dataset": dataset_name,
        "target": target_name,
        "protocol": {
            "n_blocks_per_site": n_blocks_per_site,
            "block_size": block_size,
            "seed_base": seed,
            "input_window_hours": input_hours,
            "parameters": list(parameters),
            "quantization": quantization,
            "sampling_scheme": "stratified within site",
        },
        "sites_available": len(groups),
        "sites_eligible": len(sites),
        "sites_excluded": len(excluded),
        "sites": sites,
        "excluded": excluded,
        "summary": {
            "uniform_fraction_median_across_sites": median(uniform_fractions) if uniform_fractions else None,
            "uniform_fraction_min_across_sites": min(uniform_fractions) if uniform_fractions else None,
            "uniform_fraction_max_across_sites": max(uniform_fractions) if uniform_fractions else None,
            "sites_with_all_uniform_blocks_certified": sum(value == 1.0 for value in uniform_fractions),
            "deterministic_collective_certificates": deterministic_certificates,
        },
        "interpretation": "replicação descritiva dentro de centros elegíveis; não é validação clínica nem estimativa populacional",
    }


def run_sensitivity(
    records: list[ChallengeRecord],
    n_blocks: int = 20,
    block_size: int = 8,
    seed: int = 20261210,
    sampling_scheme: str = "stratified",
    dataset_name: str = "PhysioNet/CinC Challenge 2012 — set A",
    target_name: str = "In-hospital_death",
    scenarios: dict[str, tuple[float, tuple[str, ...]]] | None = None,
    quantization: dict[str, float] | None = None,
) -> dict[str, Any]:
    """Executa a análise de estabilidade em janelas e domínios pré-especificados."""
    scenario_definitions = dict(SENSITIVITY_SCENARIOS if scenarios is None else scenarios)
    quantization = dict(DEFAULT_QUANTIZATION if quantization is None else quantization)
    results = {}
    for offset, (name, (input_hours, parameters)) in enumerate(scenario_definitions.items()):
        results[name] = run_validation(
            records,
            n_blocks=n_blocks,
            block_size=block_size,
            seed=seed + offset,
            input_hours=input_hours,
            parameters=parameters,
            quantization=quantization,
            sampling_scheme=sampling_scheme,
            dataset_name=dataset_name,
            target_name=target_name,
        )
    return {
        "scenarios": {
            name: {
                "records_eligible": value["records_eligible"],
                "protocol": value["protocol"],
                "modes": {mode: data["summary"] for mode, data in value["modes"].items()},
            }
            for name, value in results.items()
        },
        "interpretation": "sensibilidade por blocos; não é uma análise confirmatória independente",
    }
