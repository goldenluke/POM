"""Kernels finitos controlados, POM exaustivo e certificados racionais."""

from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations
from typing import Any

from EMAR_SB_v4 import hybrid_recovery


def _fraction(value: str | int | float | F) -> F:
    if isinstance(value, F):
        return value
    return F(value) if isinstance(value, int) else F(str(value))


def _coordinate_outcomes(base: int | None, mask: F, noise: F) -> list[tuple[int | None, F]]:
    if base is None:
        return [(None, F(1))]
    if mask < 0 or noise < 0 or mask + noise > 1:
        raise ValueError("invalid mask/noise probabilities")
    return [(None, mask), (base, F(1) - mask - noise), (base - 1, noise / 2), (base + 1, noise / 2)]


def build_kernel(base_rows: list[list[int | None]], mask_probability: F = F(1, 5), noise_probability: F = F(1, 10)) -> tuple[list[list[F]], list[tuple[int | None, ...]]]:
    states: dict[tuple[int | None, ...], int] = {}
    distributions: list[dict[tuple[int | None, ...], F]] = []
    for row in base_rows:
        current: dict[tuple[int | None, ...], F] = {(): F(1)}
        for value in row:
            next_values: dict[tuple[int | None, ...], F] = {}
            for prefix, probability in current.items():
                for outcome, mass in _coordinate_outcomes(value, mask_probability, noise_probability):
                    state = prefix + (outcome,)
                    next_values[state] = next_values.get(state, F(0)) + probability * mass
            current = next_values
        if sum(current.values(), F(0)) != 1:
            raise ArithmeticError("kernel row does not sum to one")
        distributions.append(current)
        for state in current:
            states.setdefault(state, len(states))
    alphabet = [None] * len(states)
    for state, index in states.items():
        alphabet[index] = state
    kernel = [[distribution.get(state, F(0)) for state in alphabet] for distribution in distributions]
    return kernel, alphabet


def _risk(result: dict[str, Any]) -> dict[str, Any]:
    prior = list(result.get("prior", []))
    return {
        "lower": float(result["lower"]),
        "upper": float(result["upper"]),
        "gap": float(result["gap"]),
        "lower_exact": str(result["lower"]),
        "upper_exact": str(result["upper"]),
        "gap_exact": str(result["gap"]),
        "optimal": bool(result.get("optimal", False)),
        "method": result.get("method"),
        "decoder": [float(value) for value in result.get("decoder", [])],
        "prior": [float(value) for value in prior],
        "prior_exact": [str(value) for value in prior],
        "prior_support": [index for index, value in enumerate(prior) if value > 0],
    }


def _subset_row(result: dict[str, Any], subset: tuple[int, ...], identifiers: list[int]) -> dict[str, Any]:
    risk = _risk(result)
    support = [subset[index] for index in risk["prior_support"] if index < len(subset)]
    return {
        "subset_indices": list(subset),
        "subset_identifiers": [int(identifiers[index]) for index in subset],
        "lower": risk["lower"],
        "upper": risk["upper"],
        "gap": risk["gap"],
        "lower_exact": risk["lower_exact"],
        "upper_exact": risk["upper_exact"],
        "gap_exact": risk["gap_exact"],
        "optimal": risk["optimal"],
        "method": risk["method"],
        "prior_exact": risk["prior_exact"],
        "prior_support_indices": support,
        "prior_support_identifiers": [int(identifiers[index]) for index in support],
    }


def _profile_rows(subset_rows: list[dict[str, Any]], n: int, global_lower: str, global_upper: str) -> tuple[list[dict[str, Any]], tuple[int, int]]:
    rows: list[dict[str, Any]] = []
    cumulative_lower = 0.0
    cumulative_upper = 0.0
    cumulative_lower_exact = F(0)
    cumulative_upper_exact = F(0)
    lower_witness: dict[str, Any] | None = None
    upper_witness: dict[str, Any] | None = None
    for k in range(1, n + 1):
        exact = [row for row in subset_rows if len(row["subset_indices"]) == k]
        if not exact:
            continue
        exact_lower_row = max(exact, key=lambda row: (row["lower"], row["upper"]))
        exact_upper_row = max(exact, key=lambda row: (row["upper"], row["lower"]))
        exact_lower = exact_lower_row["lower"]
        exact_upper = exact_upper_row["upper"]
        exact_lower_fraction = max(F(row["lower_exact"]) for row in exact)
        exact_upper_fraction = max(F(row["upper_exact"]) for row in exact)
        if exact_lower > cumulative_lower:
            cumulative_lower = exact_lower
            lower_witness = exact_lower_row
        if exact_lower_fraction > cumulative_lower_exact:
            cumulative_lower_exact = exact_lower_fraction
        if exact_upper > cumulative_upper:
            cumulative_upper = exact_upper
            upper_witness = exact_upper_row
        if exact_upper_fraction > cumulative_upper_exact:
            cumulative_upper_exact = exact_upper_fraction
        rows.append({
            "k": k,
            "lower": cumulative_lower,
            "upper": cumulative_upper,
            "lower_exact_k": str(exact_lower_fraction),
            "upper_exact_k": str(exact_upper_fraction),
            "lower_exact": str(cumulative_lower_exact),
            "upper_exact": str(cumulative_upper_exact),
            "witness": lower_witness["subset_identifiers"] if lower_witness else None,
            "witness_upper": upper_witness["subset_identifiers"] if upper_witness else None,
        })
    global_lower_fraction = F(global_lower)
    global_upper_fraction = F(global_upper)
    possible = [row["k"] for row in rows if F(row["upper_exact"]) >= global_lower_fraction]
    proven = [row["k"] for row in rows if F(row["lower_exact"]) >= global_upper_fraction]
    return rows, (min(possible) if possible else n, min(proven) if proven else n)


def _subset_evaluation(
    kernel: list[list[F]],
    targets: list[F],
    identifiers: list[int],
    scales: list[F],
    exhaustive: bool,
) -> list[dict[str, Any]]:
    n = len(targets)
    subsets: list[tuple[int, ...]] = []
    if exhaustive:
        subsets = [subset for k in range(1, n + 1) for subset in combinations(range(n), k)]
    else:
        subsets = [(index,) for index in range(n)]
        subsets.extend(combinations(range(n), 2))
        full = tuple(range(n))
        if full not in subsets:
            subsets.append(full)
    rows: list[dict[str, Any]] = []
    for subset in subsets:
        result = hybrid_recovery(
            [kernel[index] for index in subset],
            [targets[index] for index in subset],
            [scales[index] for index in subset],
        )
        rows.append(_subset_row(result, subset, identifiers))
    return rows


def _connected_components(n: int, edges: set[tuple[int, int]]) -> list[list[int]]:
    adjacency = [[] for _ in range(n)]
    for left, right in edges:
        adjacency[left].append(right)
        adjacency[right].append(left)
    components: list[list[int]] = []
    unseen = set(range(n))
    while unseen:
        root = min(unseen)
        stack = [root]
        unseen.remove(root)
        component = []
        while stack:
            node = stack.pop()
            component.append(node)
            for neighbor in adjacency[node]:
                if neighbor in unseen:
                    unseen.remove(neighbor)
                    stack.append(neighbor)
        components.append(sorted(component))
    return sorted(components, key=lambda item: (item[0], len(item)))


def structural_summary(
    kernel: list[list[F]],
    targets: list[F],
    scales: list[F],
    alphabet: list[tuple[int | None, ...]],
    global_row: dict[str, Any],
) -> dict[str, Any]:
    """Describe support overlap and constraint connectivity without causal claims."""
    supports = [
        {state for state, mass in enumerate(row) if mass > 0}
        for row in kernel
    ]
    intersections = []
    edges: set[tuple[int, int]] = set()
    for left, right in combinations(range(len(kernel)), 2):
        intersection = supports[left] & supports[right]
        union = supports[left] | supports[right]
        jaccard = len(intersection) / len(union) if union else 0.0
        overlap_mass = sum(min(kernel[left][state], kernel[right][state]) for state in intersection)
        intersections.append((jaccard, overlap_mass))
        if intersection:
            edges.add((left, right))
    degrees = [sum(node in edge for edge in edges) for node in range(len(kernel))]
    components = _connected_components(len(kernel), edges)
    prior = [_fraction(value) for value in global_row.get("prior_exact", [])]
    prior_support = [index for index, value in enumerate(prior) if value > 0]
    target_values = [float(value) for value in targets]
    return {
        "action_dimension": len(alphabet),
        "support_sizes": [len(support) for support in supports],
        "support_size_min": min((len(support) for support in supports), default=0),
        "support_size_max": max((len(support) for support in supports), default=0),
        "support_overlap_pairs": sum(1 for jaccard, _ in intersections if jaccard > 0),
        "support_overlap_jaccard_mean": sum(jaccard for jaccard, _ in intersections) / len(intersections) if intersections else 0.0,
        "support_overlap_mass_mean": sum(mass for _, mass in intersections) / len(intersections) if intersections else 0.0,
        "constraint_edges": len(edges),
        "constraint_components": len(components),
        "constraint_component_sizes": [len(component) for component in components],
        "constraint_degree_min": min(degrees, default=0),
        "constraint_degree_max": max(degrees, default=0),
        "constraint_max_degree_nodes": [index for index, degree in enumerate(degrees) if degree == max(degrees, default=0)],
        "constraint_graph_density": (2 * len(edges) / (len(kernel) * (len(kernel) - 1))) if len(kernel) > 1 else 0.0,
        "constraint_graph_complete": len(edges) == len(kernel) * (len(kernel) - 1) // 2,
        "target_range": max(target_values, default=0.0) - min(target_values, default=0.0),
        "target_mean": sum(target_values) / len(target_values) if target_values else 0.0,
        "target_scale_min": float(min(scales)) if scales else 0.0,
        "target_scale_max": float(max(scales)) if scales else 0.0,
        "least_favorable_support_indices": prior_support,
        "least_favorable_support_size": len(prior_support),
        "interpretation": "descrição de suporte e conectividade da instância; não é condição causal nem teorema estrutural",
    }


def analyze_kernel(
    base_rows: list[list[int | None]],
    targets: list[float],
    identifiers: list[int],
    config: dict[str, Any],
    exhaustive_profile: bool = True,
) -> dict[str, Any]:
    kernel_config = config["pom_kernel"]
    mask_probability = _fraction(kernel_config.get("mask_probability", "1/5"))
    noise_probability = _fraction(kernel_config.get("noise_probability", "1/10"))
    kernel, alphabet = build_kernel(base_rows, mask_probability=mask_probability, noise_probability=noise_probability)
    rational_targets = [_fraction(value) for value in targets]
    target_scale = _fraction(kernel_config.get("target_scale", 1))
    if "target_scales" in kernel_config:
        scales = [_fraction(value) for value in kernel_config["target_scales"]]
        if len(scales) != len(targets):
            raise ValueError("target_scales must have one entry per history")
    else:
        scales = [target_scale] * len(targets)
    subset_rows = _subset_evaluation(kernel, rational_targets, identifiers, scales, exhaustive_profile)
    global_subset = tuple(range(len(targets)))
    global_row = next(row for row in subset_rows if tuple(row["subset_indices"]) == global_subset)
    pair_rows = [row for row in subset_rows if len(row["subset_indices"]) == 2]
    pair_max_upper_row = max(pair_rows, key=lambda row: (row["upper"], row["lower"])) if pair_rows else None
    pair_max_lower_row = max(pair_rows, key=lambda row: (row["lower"], row["upper"])) if pair_rows else None
    global_lower = global_row["lower"]
    global_upper = global_row["upper"]
    pair_max_upper = pair_max_upper_row["upper"] if pair_max_upper_row else 0.0
    pair_max_lower = pair_max_lower_row["lower"] if pair_max_lower_row else 0.0
    profile_rows, kappa_interval = _profile_rows(
        subset_rows,
        len(targets),
        global_row["lower_exact"],
        global_row["upper_exact"],
    )
    structure = structural_summary(kernel, rational_targets, scales, alphabet, global_row)
    pair_exact_global = bool(
        pair_rows
        and any(
            row["lower_exact"] == global_row["lower_exact"]
            and row["upper_exact"] == global_row["upper_exact"]
            and row["gap_exact"] == "0"
            for row in pair_rows
        )
    )
    if global_row["lower_exact"] == global_row["upper_exact"] and pair_exact_global:
        collective_status = "no_collective_excess_certified"
    elif global_lower > pair_max_upper + 1e-12:
        collective_status = "collective_excess_certified"
    elif global_upper <= pair_max_lower + 1e-12:
        collective_status = "no_collective_excess_certified_by_intervals"
    else:
        collective_status = "inconclusive_between_bounds"
    full_count = 2 ** len(targets) - 1
    return {
        "scales_exact": [str(value) for value in scales],
        "kernel": {
            "histories": len(kernel),
            "states": len(alphabet),
            "row_mass_exact": all(sum(row, F(0)) == 1 for row in kernel),
            "mechanism": {
                "quantized_base": True,
                "mask_probability": str(mask_probability),
                "noise_probability": str(noise_probability),
                "noise_support": "plus_or_minus_one_bin",
                "temporal_loss": "input window restricted to first 6 hours",
                "target_scale": str(target_scale),
            },
        },
        "global": {
            "lower": global_row["lower"],
            "upper": global_row["upper"],
            "gap": global_row["gap"],
            "lower_exact": global_row["lower_exact"],
            "upper_exact": global_row["upper_exact"],
            "gap_exact": global_row["gap_exact"],
            "optimal": global_row["optimal"],
            "method": global_row["method"],
            "prior_exact": global_row["prior_exact"],
            "prior_support_identifiers": global_row["prior_support_identifiers"],
        },
        "pair_restricted": {
            "pairs": len(pair_rows),
            "max_upper": pair_max_upper,
            "max_upper_exact": pair_max_upper_row["upper_exact"] if pair_max_upper_row else None,
            "max_upper_witness": pair_max_upper_row["subset_identifiers"] if pair_max_upper_row else None,
            "max_lower": pair_max_lower,
            "max_lower_exact": pair_max_lower_row["lower_exact"] if pair_max_lower_row else None,
            "max_lower_witness": pair_max_lower_row["subset_identifiers"] if pair_max_lower_row else None,
            "all_pairs_exact": all(row["gap_exact"] == "0" for row in pair_rows),
        },
        "profile_subproblem": {
            "histories": len(targets),
            "subset_count": len(subset_rows),
            "expected_subset_count": full_count,
            "exhaustive": exhaustive_profile and len(subset_rows) == full_count,
            "rows": profile_rows,
            "kappa_interval": list(kappa_interval),
            "ratio_global_to_O2_upper": global_upper / pair_max_upper if pair_max_upper else None,
            "ratio_global_to_O2_lower": global_lower / pair_max_lower if pair_max_lower else None,
        },
        "subset_results": subset_rows,
        "structure": structure,
        "collective_comparison": {
            "status": collective_status,
            "global_lower": global_lower,
            "global_upper": global_upper,
            "pair_max_lower": pair_max_lower,
            "pair_max_upper": pair_max_upper,
            "global_exact_equals_pair_exact": pair_exact_global,
            "global_witness_identifiers": global_row["subset_identifiers"],
            "global_prior_exact": global_row["prior_exact"],
        },
        "interpretation": "controlled finite kernel; not estimated clinical noise and not a claim about population risk",
    }


def certificate_payload(result: dict[str, Any]) -> dict[str, Any]:
    """Serialize a solver certificate without converting rational values to floats."""
    return {
        "lower_exact": str(result["lower"]),
        "upper_exact": str(result["upper"]),
        "gap_exact": str(result["gap"]),
        "decoder_exact": [str(value) for value in result.get("decoder", [])],
        "prior_exact": [str(value) for value in result.get("prior", [])],
        "signed_exact": [[str(value) for value in row] for row in result.get("signed", [])],
        "flow_exact": [str(value) for value in result.get("flow", [])],
        "residual_exact": [str(value) for value in result.get("residual", [])],
        "dual_feasible": bool(result.get("dual_feasible", False)),
        "optimal": bool(result.get("optimal", False)),
        "method": result.get("method"),
    }


def build_published_problem(
    base_rows: list[list[int | None]],
    targets: list[float],
    identifiers: list[int],
    config: dict[str, Any],
    analysis: dict[str, Any],
) -> dict[str, Any]:
    """Publish a finite kernel and certificates for an independently auditable scenario."""
    kernel_config = config["pom_kernel"]
    mask_probability = _fraction(kernel_config.get("mask_probability", "1/5"))
    noise_probability = _fraction(kernel_config.get("noise_probability", "1/10"))
    kernel, alphabet = build_kernel(base_rows, mask_probability, noise_probability)
    rational_targets = [_fraction(value) for value in targets]
    target_scale = _fraction(kernel_config.get("target_scale", 1))
    scales = [target_scale] * len(targets)
    id_to_index = {int(identifier): index for index, identifier in enumerate(identifiers)}
    selected: dict[str, tuple[int, ...]] = {"global": tuple(range(len(identifiers)))}
    pair_ids = analysis["pair_restricted"].get("max_upper_witness")
    if pair_ids:
        selected["pair_witness"] = tuple(id_to_index[int(identifier)] for identifier in pair_ids)
    profile_rows = analysis["profile_subproblem"].get("rows", [])
    kappa = analysis["profile_subproblem"].get("kappa_interval", [len(identifiers), len(identifiers)])[0]
    critical_row = next((row for row in profile_rows if row["k"] == kappa), None)
    if critical_row and critical_row.get("witness"):
        selected["minimal_collective"] = tuple(id_to_index[int(identifier)] for identifier in critical_row["witness"])
    for row in profile_rows:
        if row.get("witness"):
            selected[f"profile_k_{row['k']}"] = tuple(id_to_index[int(identifier)] for identifier in row["witness"])
    certificates: dict[str, Any] = {}
    for name, subset in selected.items():
        result = hybrid_recovery(
            [kernel[index] for index in subset],
            [rational_targets[index] for index in subset],
            [scales[index] for index in subset],
        )
        certificates[name] = {
            "subset_indices": list(subset),
            "subset_identifiers": [int(identifiers[index]) for index in subset],
            "targets_exact": [str(rational_targets[index]) for index in subset],
            "scales_exact": [str(scales[index]) for index in subset],
            "certificate": certificate_payload(result),
        }
    global_lower = _fraction(analysis["global"]["lower_exact"])
    pair_upper = _fraction(analysis["pair_restricted"]["max_upper_exact"])
    excess = global_lower - pair_upper
    return {
        "scenario": "historicos_intermediarios",
        "selection": "middle8",
        "identifiers": [int(identifier) for identifier in identifiers],
        "base_rows": base_rows,
        "targets_exact": [str(value) for value in rational_targets],
        "scales_exact": [str(value) for value in scales],
        "mask_probability": str(mask_probability),
        "noise_probability": str(noise_probability),
        "kernel_states": [list(state) for state in alphabet],
        "kernel_exact": [[str(value) for value in row] for row in kernel],
        "subset_count": analysis["profile_subproblem"]["subset_count"],
        "expected_subset_count": analysis["profile_subproblem"]["expected_subset_count"],
        "subset_results": analysis.get("subset_results", []),
        "profile": profile_rows,
        "structure": analysis.get("structure", {}),
        "kappa_interval": analysis["profile_subproblem"]["kappa_interval"],
        "minimal_collective_subset": certificates.get("minimal_collective"),
        "pair_witness": certificates.get("pair_witness"),
        "certificates": certificates,
        "global_lower_exact_from_profile": str(global_lower),
        "pair_upper_exact_from_profile": str(pair_upper),
        "excess_lower_minus_pair_upper_exact": str(excess),
        "excess_lower_minus_pair_upper": float(excess),
        "interpretation": "certificate validity and strict lower-vs-upper separation; not an estimate of clinical risk",
    }
