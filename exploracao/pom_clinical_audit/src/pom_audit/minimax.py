"""Solução, certificação e diagnóstico do problema minimax finito."""

from __future__ import annotations

import time
from fractions import Fraction as F
from itertools import combinations
from statistics import mean
from typing import Any, Iterable

from .data import PatientRecord
from .representations import Channel, RepresentationConfig, build_kernel


def _solver() -> Any:
    from .finite_solver import hybrid_recovery

    return hybrid_recovery


def fraction_text(value: F) -> str:
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def result_summary(result: dict[str, Any]) -> dict[str, Any]:
    return {
        "lower": fraction_text(result["lower"]),
        "upper": fraction_text(result["upper"]),
        "gap": fraction_text(result["gap"]),
        "lower_float": float(result["lower"]),
        "upper_float": float(result["upper"]),
        "optimal": bool(result.get("optimal", result["gap"] == 0)),
        "method": result.get("method", "verified_bounds"),
    }


def common_private_support_solution(
    kernel: list[list[F]],
    targets: list[F],
    scales: list[F] | None = None,
) -> dict[str, Any] | None:
    """Resolve kernels com componente comum idêntica e resto privado.

    Se cada coluna é privada de um histórico ou tem a mesma massa em todas as
    linhas, o decodificador recupera exatamente o alvo nos suportes privados. Na
    parte comum, Jensen reduz o problema a uma única ação e o ótimo é o ponto
    médio dos alvos extremos. Assim ``S = q (max g - min g) / 2 = O_2``.
    """

    if not kernel or len(kernel) != len(targets) or any(len(row) != len(kernel[0]) for row in kernel):
        return None
    normalized_scales = [F(1)] * len(targets) if scales is None else list(scales)
    if len(normalized_scales) != len(targets) or any(value <= 0 for value in normalized_scales):
        return None
    histories = len(kernel)
    common_columns: list[int] = []
    private_owner: dict[int, int] = {}
    for column in range(len(kernel[0])):
        support = [index for index, row in enumerate(kernel) if row[column] > 0]
        if len(support) <= 1:
            if support:
                private_owner[column] = support[0]
            continue
        if len(support) != histories:
            return None
        masses = {kernel[index][column] for index in support}
        if len(masses) != 1:
            return None
        common_columns.append(column)
    common_mass = sum((kernel[0][column] for column in common_columns), F(0))
    radius, extreme_indices = max(
        (
            abs(targets[left] - targets[right])
            / (normalized_scales[left] + normalized_scales[right]),
            (left, right),
        )
        for left in range(histories)
        for right in range(left, histories)
    )
    feasible_low = max(
        target - radius * scale for target, scale in zip(targets, normalized_scales)
    )
    feasible_high = min(
        target + radius * scale for target, scale in zip(targets, normalized_scales)
    )
    if feasible_low > feasible_high:
        raise ArithmeticError("intervalo de Chebyshev normalizado inconsistente")
    center = (feasible_low + feasible_high) / 2
    decoder = [center] * len(kernel[0])
    for column, owner in private_owner.items():
        decoder[column] = targets[owner]
    risk = common_mass * radius
    left, right = extreme_indices
    prior = [F(0)] * histories
    if left == right or radius == 0:
        prior[left] = F(1)
    else:
        denominator = normalized_scales[left] + normalized_scales[right]
        prior[left] = normalized_scales[left] / denominator
        prior[right] = normalized_scales[right] / denominator
    return {
        "lower": risk,
        "upper": risk,
        "gap": F(0),
        "decoder": decoder,
        "prior": prior,
        "optimal": True,
        "method": "common_atom_private_support_formula",
        "common_mass": common_mass,
        "extreme_indices": (left, right),
    }


def solve_kernel(
    kernel: list[list[F]],
    targets: list[F],
    scales: list[F] | None = None,
) -> dict[str, Any]:
    if len(kernel) != len(targets) or not kernel:
        raise ValueError("família vazia ou dimensões incompatíveis")
    normalized_scales = [F(1)] * len(targets) if scales is None else list(scales)
    if len(normalized_scales) != len(targets) or any(value <= 0 for value in normalized_scales):
        raise ValueError("escalas incompatíveis ou não positivas")
    width = len(kernel[0])
    if width == 0 or any(
        len(row) != width or any(value < 0 for value in row) or sum(row, F(0)) != 1
        for row in kernel
    ):
        raise ValueError("kernel inválido")
    if len(kernel) == 1 or len(set(targets)) == 1:
        decoder = [targets[0]] * len(kernel[0])
        return {
            "lower": F(0),
            "upper": F(0),
            "gap": F(0),
            "decoder": decoder,
            "prior": [F(1)] + [F(0)] * (len(kernel) - 1),
            "optimal": True,
            "method": "analytical_zero",
        }
    special = common_private_support_solution(kernel, targets, normalized_scales)
    if special is not None:
        return special
    return _solver()(kernel, targets, normalized_scales)


def deterministic_risk(states: list[tuple[int, ...]], targets: list[F]) -> dict[str, Any]:
    """Fórmula analítica para ações livres e perda absoluta escalar."""

    groups: dict[tuple[int, ...], list[tuple[int, F]]] = {}
    for index, (state, target) in enumerate(zip(states, targets)):
        groups.setdefault(state, []).append((index, target))
    best = F(0)
    witness: tuple[int, ...] = (0,)
    for members in groups.values():
        low = min(members, key=lambda item: item[1])
        high = max(members, key=lambda item: item[1])
        risk = (high[1] - low[1]) / 2
        if risk > best:
            best = risk
            witness = (low[0], high[0]) if low[0] != high[0] else (low[0],)
    return {
        "lower": best,
        "upper": best,
        "gap": F(0),
        "decoder": [],
        "prior": [],
        "optimal": True,
        "method": "deterministic_pair_formula",
        "witness": witness,
    }


def risk_block(
    records: Iterable[PatientRecord],
    config: RepresentationConfig,
    channel: Channel,
) -> dict[str, Any]:
    selected = tuple(records)
    kernel, alphabet, distributions = build_kernel(selected, config, channel)
    targets = [record.target for record in selected]
    started = time.perf_counter()
    if channel.mode == "deterministic":
        states = [next(iter(distribution)) for distribution in distributions]
        result = deterministic_risk(states, targets)
    else:
        result = solve_kernel(kernel, targets)
    elapsed = time.perf_counter() - started
    return {
        "raw": result,
        "risk": result_summary(result),
        "kernel": kernel,
        "alphabet": alphabet,
        "targets": targets,
        "distributions": distributions,
        "solver_seconds": elapsed,
    }


def overlap_diagnostics(
    kernel: list[list[F]],
    alphabet: tuple[tuple[int, ...], ...],
    targets: list[F] | None = None,
) -> dict[str, Any]:
    overlaps = [
        sum((min(kernel[left][column], kernel[right][column]) for column in range(len(alphabet))), F(0))
        for left, right in combinations(range(len(kernel)), 2)
    ]
    support_counts = [sum(value > 0 for value in row) for row in kernel]
    support_sizes = [sum(row[column] > 0 for row in kernel) for column in range(len(alphabet))]
    shared_states = sum(size >= 2 for size in support_sizes)
    common_states = sum(size == len(kernel) for size in support_sizes)
    partially_shared_states = sum(1 < size < len(kernel) for size in support_sizes)
    empty_columns = [index for index, state in enumerate(alphabet) if state[0] == 0]
    empty_mass = (
        mean(float(sum(row[column] for column in empty_columns)) for row in kernel)
        if kernel and empty_columns
        else 0.0
    )
    special = common_private_support_solution(kernel, targets) if targets is not None else None
    return {
        "states": len(alphabet),
        "shared_states": shared_states,
        "common_states": common_states,
        "partially_shared_states": partially_shared_states,
        "support_min": min(support_counts, default=0),
        "support_max": max(support_counts, default=0),
        "pair_overlap_mean": mean(map(float, overlaps)) if overlaps else 0.0,
        "pair_overlap_max": max(map(float, overlaps), default=0.0),
        "empty_mask_mass_mean": empty_mass,
        "common_private_support_formula_applies": special is not None,
        "common_component_mass": float(special["common_mass"]) if special is not None else None,
        "formula_risk": float(special["lower"]) if special is not None else None,
    }


def audit_block(
    records: Iterable[PatientRecord],
    config: RepresentationConfig,
    channel: Channel,
    include_pairs: bool = True,
) -> dict[str, Any]:
    selected = tuple(records)
    evaluation = risk_block(selected, config, channel)
    full = evaluation["raw"]
    pairs: list[tuple[tuple[int, int], dict[str, Any]]] = []
    if include_pairs:
        kernel = evaluation["kernel"]
        targets = evaluation["targets"]
        for left, right in combinations(range(len(selected)), 2):
            pair = solve_kernel([kernel[left], kernel[right]], [targets[left], targets[right]])
            pairs.append(((left, right), pair))
    pair_lower = max((result["lower"] for _, result in pairs), default=F(0))
    pair_upper = max((result["upper"] for _, result in pairs), default=F(0))
    delta_lower = full["lower"] - pair_upper
    delta_upper = full["upper"] - pair_lower
    if delta_lower > 0:
        classification = "collective_excess_certified"
    elif delta_upper <= 0:
        classification = "no_collective_excess_certified"
    else:
        classification = "inconclusive_between_bounds"
    max_pair = max(pairs, key=lambda item: (item[1]["upper"], item[1]["lower"]), default=None)
    return {
        "configuration": config.identifier,
        "channel": channel.identifier,
        "histories": len(selected),
        "global": result_summary(full),
        "pairwise_lower": fraction_text(pair_lower),
        "pairwise_upper": fraction_text(pair_upper),
        "pairwise_lower_float": float(pair_lower),
        "pairwise_upper_float": float(pair_upper),
        "delta_lower": fraction_text(delta_lower),
        "delta_upper": fraction_text(delta_upper),
        "delta_lower_float": float(delta_lower),
        "delta_upper_float": float(delta_upper),
        "collective_class": classification,
        "max_pair_indices": list(max_pair[0]) if max_pair else None,
        "geometry": overlap_diagnostics(evaluation["kernel"], evaluation["alphabet"], evaluation["targets"]),
        "solver_seconds": evaluation["solver_seconds"],
        "_raw": evaluation,
    }


def audit_prebuilt_kernel(
    kernel: list[list[F]],
    alphabet: tuple[tuple[int, ...], ...],
    targets: list[F],
    include_pairs: bool = True,
) -> dict[str, Any]:
    """Audita um kernel já construído por um codec alternativo."""

    started = time.perf_counter()
    full = solve_kernel(kernel, targets)
    pairs: list[tuple[tuple[int, int], dict[str, Any]]] = []
    if include_pairs:
        for left, right in combinations(range(len(targets)), 2):
            result = solve_kernel(
                [kernel[left], kernel[right]], [targets[left], targets[right]]
            )
            pairs.append(((left, right), result))
    pair_lower = max((result["lower"] for _, result in pairs), default=F(0))
    pair_upper = max((result["upper"] for _, result in pairs), default=F(0))
    delta_lower = full["lower"] - pair_upper
    delta_upper = full["upper"] - pair_lower
    if delta_lower > 0:
        classification = "collective_excess_certified"
    elif delta_upper <= 0:
        classification = "no_collective_excess_certified"
    else:
        classification = "inconclusive_between_bounds"
    max_pair = max(
        pairs,
        key=lambda item: (item[1]["upper"], item[1]["lower"]),
        default=None,
    )
    evaluation = {
        "raw": full,
        "risk": result_summary(full),
        "kernel": kernel,
        "alphabet": alphabet,
        "targets": targets,
        "solver_seconds": time.perf_counter() - started,
    }
    return {
        "histories": len(targets),
        "global": result_summary(full),
        "pairwise_lower": fraction_text(pair_lower),
        "pairwise_upper": fraction_text(pair_upper),
        "pairwise_lower_float": float(pair_lower),
        "pairwise_upper_float": float(pair_upper),
        "delta_lower": fraction_text(delta_lower),
        "delta_upper": fraction_text(delta_upper),
        "delta_lower_float": float(delta_lower),
        "delta_upper_float": float(delta_upper),
        "collective_class": classification,
        "max_pair_indices": list(max_pair[0]) if max_pair else None,
        "geometry": overlap_diagnostics(kernel, alphabet, targets),
        "solver_seconds": evaluation["solver_seconds"],
        "_raw": evaluation,
    }


def inclusion_minimal_witness(evaluation: dict[str, Any]) -> dict[str, Any]:
    """Obtém testemunha por suporte dual e deleção; não promete cardinalidade mínima."""

    base = evaluation["raw"]
    kernel = evaluation["kernel"]
    targets = evaluation["targets"]
    if base["gap"] != 0:
        return {"indices": list(range(len(targets))), "status": "unresolved_full_interval", "calls": 0}
    witness = [index for index, weight in enumerate(base.get("prior", ())) if weight > 0]
    if not witness:
        witness = list(range(len(targets)))
    calls = 0
    for candidate in witness[:]:
        if len(witness) == 1:
            break
        reduced = [index for index in witness if index != candidate]
        result = solve_kernel([kernel[index] for index in reduced], [targets[index] for index in reduced])
        calls += 1
        if result["lower"] == base["lower"] == result["upper"]:
            witness = reduced
    return {"indices": witness, "status": "inclusion_minimal_exact", "calls": calls}


def full_profile(evaluation: dict[str, Any]) -> dict[str, Any]:
    """Enumera todas as subfamílias para blocos pequenos e certifica o perfil."""

    kernel = evaluation["kernel"]
    targets = evaluation["targets"]
    n = len(targets)
    if n > 10:
        raise ValueError("perfil exaustivo limitado a dez históricos")
    rows = []
    cumulative_lower = cumulative_upper = F(0)
    cumulative_witness: tuple[int, ...] = (0,)
    calls = 0
    for order in range(1, n + 1):
        exact_lower = exact_upper = F(0)
        exact_witness: tuple[int, ...] | None = None
        all_exact = True
        for subset in combinations(range(n), order):
            result = solve_kernel([kernel[index] for index in subset], [targets[index] for index in subset])
            calls += 1
            if result["lower"] > exact_lower or exact_witness is None:
                exact_lower = result["lower"]
                exact_witness = subset
            exact_upper = max(exact_upper, result["upper"])
            all_exact = all_exact and result["gap"] == 0
        if exact_lower > cumulative_lower:
            cumulative_lower = exact_lower
            cumulative_witness = exact_witness or cumulative_witness
        cumulative_upper = max(cumulative_upper, exact_upper)
        rows.append(
            {
                "order": order,
                "lower": fraction_text(cumulative_lower),
                "upper": fraction_text(cumulative_upper),
                "lower_float": float(cumulative_lower),
                "upper_float": float(cumulative_upper),
                "witness_indices": list(cumulative_witness),
                "all_subproblems_exact": all_exact,
            }
        )
    global_lower = evaluation["raw"]["lower"]
    global_upper = evaluation["raw"]["upper"]
    exact_orders = [row["order"] for row in rows if F(row["lower"]) >= global_upper and F(row["upper"]) <= global_lower]
    return {
        "rows": rows,
        "critical_order": min(exact_orders) if exact_orders else None,
        "solver_calls": calls,
        "status": "exact" if exact_orders and all(row["all_subproblems_exact"] for row in rows) else "bounded",
    }
