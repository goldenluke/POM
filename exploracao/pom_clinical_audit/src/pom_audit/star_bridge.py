"""Ponte auditável entre kernels finitos gerais e estrelas heterogêneas.

A projeção é construtiva, não uma afirmação de que o kernel observado seja uma
estrela. Ela produz uma estrela exata próxima segundo um procedimento declarado;
a distância linha a linha em variação total controla a diferença entre riscos.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations
from statistics import mean
from typing import Any, Iterable

from scipy.optimize import linear_sum_assignment

from .minimax import fraction_text, solve_kernel


def total_variation(left: Iterable[F], right: Iterable[F]) -> F:
    left_values = tuple(left)
    right_values = tuple(right)
    if len(left_values) != len(right_values):
        raise ValueError("linhas com dimensões incompatíveis")
    return sum((abs(a - b) for a, b in zip(left_values, right_values)), F(0)) / 2


def kernel_stability_bound(
    kernel: list[list[F]],
    approximation: list[list[F]],
    targets: list[F],
    scales: list[F] | None = None,
) -> dict[str, Any]:
    """Cota uniforme para perda absoluta após perturbação do kernel.

    Se ``max_i TV(K_i,Q_i) <= epsilon``, o decodificador pode ser truncado ao
    intervalo dos alvos. Assim a perda escalada fica em
    ``[0, diameter/min(scales)]`` e cada risco minimax muda no máximo por
    ``radius = epsilon * diameter/min(scales)``. O excesso coletivo, diferença
    entre dois funcionais de risco, muda no máximo por ``2*radius``.
    """

    if not kernel or len(kernel) != len(approximation) or len(kernel) != len(targets):
        raise ValueError("kernel, aproximação e alvos incompatíveis")
    if any(len(left) != len(right) for left, right in zip(kernel, approximation)):
        raise ValueError("alfabetos incompatíveis")
    selected_scales = [F(1)] * len(targets) if scales is None else scales
    if len(selected_scales) != len(targets) or any(scale <= 0 for scale in selected_scales):
        raise ValueError("escalas devem ser positivas e compatíveis")
    row_tv = [total_variation(left, right) for left, right in zip(kernel, approximation)]
    epsilon = max(row_tv, default=F(0))
    diameter = max(targets) - min(targets)
    loss_bound = diameter / min(selected_scales)
    radius = epsilon * loss_bound
    return {
        "epsilon": epsilon,
        "row_total_variation": row_tv,
        "target_diameter": diameter,
        "loss_bound": loss_bound,
        "risk_radius": radius,
        "collective_excess_radius": 2 * radius,
    }


def _star_candidate(
    kernel: list[list[F]],
    center: int,
    center_weight: float,
) -> dict[str, Any] | None:
    histories = len(kernel)
    width = len(kernel[0])
    leaves = [index for index in range(histories) if index != center]
    support = [column for column in range(width) if kernel[center][column] > 0]
    if len(support) < len(leaves):
        return None
    costs = [
        [
            -float(kernel[leaf][column]) - center_weight * float(kernel[center][column])
            for column in support
        ]
        for leaf in leaves
    ]
    rows, columns = linear_sum_assignment(costs)
    assignment = {leaves[int(row)]: support[int(column)] for row, column in zip(rows, columns)}
    selected_columns = tuple(assignment[leaf] for leaf in leaves)
    retained = sum((kernel[center][column] for column in selected_columns), F(0))
    if retained <= 0:
        return None
    star = [[F(0) for _ in range(width)] for _ in range(histories)]
    for column in selected_columns:
        star[center][column] = kernel[center][column] / retained
    for leaf, column in assignment.items():
        star[leaf][column] = F(1)
    row_tv = [total_variation(left, right) for left, right in zip(kernel, star)]
    return {
        "center_index": center,
        "leaf_to_column": assignment,
        "kernel": star,
        "row_total_variation": row_tv,
        "max_total_variation": max(row_tv),
        "mean_total_variation": mean(map(float, row_tv)),
        "center_mass_retained": retained,
        "center_weight_tradeoff": center_weight,
    }


def project_kernel_to_star(kernel: list[list[F]]) -> dict[str, Any]:
    """Constrói a melhor candidata entre projeções determinísticas declaradas.

    Para cada escolha de centro, folhas são associadas injetivamente a átomos
    positivos do centro por atribuição linear. Cinco pesos de compromisso entre
    ajuste das folhas e massa central são avaliados. O resultado minimiza
    lexicograficamente a maior TV, a TV média e a perda de massa central dentro
    dessa família de projeções; não se reivindica projeção globalmente ótima.
    """

    if len(kernel) < 2 or not kernel[0] or any(len(row) != len(kernel[0]) for row in kernel):
        raise ValueError("kernel precisa de ao menos duas linhas compatíveis")
    if any(any(value < 0 for value in row) or sum(row, F(0)) != 1 for row in kernel):
        raise ValueError("kernel estocástico inválido")
    candidates = [
        candidate
        for center in range(len(kernel))
        for tradeoff in (0.0, 0.25, 1.0, 4.0, 16.0)
        if (candidate := _star_candidate(kernel, center, tradeoff)) is not None
    ]
    if not candidates:
        raise ValueError("nenhuma linha possui suporte suficiente para uma estrela completa")
    return min(
        candidates,
        key=lambda row: (
            row["max_total_variation"],
            row["mean_total_variation"],
            -row["center_mass_retained"],
            row["center_index"],
            row["center_weight_tradeoff"],
        ),
    )


def project_largest_star_subfamily(kernel: list[list[F]]) -> dict[str, Any]:
    """Projeta a maior subfamília permitida pelo suporte de algum centro.

    A cardinalidade é maximizada antes do ajuste. A cota obtida vale somente
    para os índices retornados e não autoriza extrapolação à família original.
    """

    if len(kernel) < 2 or not kernel[0] or any(len(row) != len(kernel[0]) for row in kernel):
        raise ValueError("kernel precisa de ao menos duas linhas compatíveis")
    histories = len(kernel)
    candidates: list[dict[str, Any]] = []
    maximum_leaves = max(
        min(histories - 1, sum(value > 0 for value in kernel[center]))
        for center in range(histories)
    )
    for leaf_count in range(maximum_leaves, 0, -1):
        for center in range(histories):
            others = [index for index in range(histories) if index != center]
            if sum(value > 0 for value in kernel[center]) < leaf_count:
                continue
            for leaves in combinations(others, leaf_count):
                indices = (center, *leaves)
                subkernel = [kernel[index] for index in indices]
                for tradeoff in (0.0, 0.25, 1.0, 4.0, 16.0):
                    candidate = _star_candidate(subkernel, 0, tradeoff)
                    if candidate is None:
                        continue
                    candidate["original_indices"] = indices
                    candidate["original_center_index"] = center
                    candidate["original_leaf_to_column"] = {
                        indices[leaf]: column
                        for leaf, column in candidate["leaf_to_column"].items()
                    }
                    candidates.append(candidate)
        if candidates:
            break
    if not candidates:
        raise ValueError("nenhuma subfamília de estrela com ao menos uma folha")
    return min(
        candidates,
        key=lambda row: (
            row["max_total_variation"],
            row["mean_total_variation"],
            -row["center_mass_retained"],
            row["original_indices"],
            row["center_weight_tradeoff"],
        ),
    )


def star_formula_profile(
    star_kernel: list[list[F]],
    targets: list[F],
    center: int,
    leaf_to_column: dict[int, int],
    scales: list[F] | None = None,
) -> dict[str, Any]:
    """Calcula o perfil fechado da estrela projetada por razões de subconjunto."""

    selected_scales = [F(1)] * len(targets) if scales is None else scales
    if len(selected_scales) != len(targets) or any(scale <= 0 for scale in selected_scales):
        raise ValueError("escalas inválidas")
    leaves = tuple(sorted(leaf_to_column))
    weights = {leaf: star_kernel[center][leaf_to_column[leaf]] for leaf in leaves}
    contrasts = {leaf: targets[leaf] - targets[center] for leaf in leaves}

    rows: list[dict[str, Any]] = []
    cumulative = F(0)
    cumulative_witness: tuple[int, ...] = (center,)
    for order in range(1, len(targets) + 1):
        maximum = F(0)
        witness: tuple[int, ...] = ()
        for size in range(min(order - 1, len(leaves)) + 1):
            for subset in combinations(leaves, size):
                numerator = sum((weights[leaf] * abs(contrasts[leaf]) for leaf in subset), F(0))
                denominator = selected_scales[center] + sum(
                    (weights[leaf] * selected_scales[leaf] for leaf in subset), F(0)
                )
                ratio = numerator / denominator
                if ratio > maximum or not witness:
                    maximum = ratio
                    witness = subset
        if maximum > cumulative:
            cumulative = maximum
            cumulative_witness = (center, *witness)
        rows.append(
            {
                "order": order,
                "risk": fraction_text(cumulative),
                "risk_float": float(cumulative),
                "witness_indices": list(cumulative_witness),
            }
        )
    return {
        "rows": rows,
        "global_risk": fraction_text(cumulative),
        "global_risk_float": float(cumulative),
        "weights": {str(leaf): fraction_text(weight) for leaf, weight in weights.items()},
        "contrasts": {str(leaf): fraction_text(value) for leaf, value in contrasts.items()},
    }


def audit_star_bridge(
    kernel: list[list[F]],
    targets: list[F],
    scales: list[F] | None = None,
) -> dict[str, Any]:
    full_family = True
    structural_obstruction = None
    try:
        projection = project_kernel_to_star(kernel)
        original_indices = tuple(range(len(kernel)))
        selected_kernel = kernel
        selected_targets = targets
        selected_scales = scales
        center = projection["center_index"]
        leaf_to_column = projection["leaf_to_column"]
    except ValueError as error:
        full_family = False
        structural_obstruction = str(error)
        projection = project_largest_star_subfamily(kernel)
        original_indices = projection["original_indices"]
        selected_kernel = [kernel[index] for index in original_indices]
        selected_targets = [targets[index] for index in original_indices]
        selected_scales = [scales[index] for index in original_indices] if scales is not None else None
        center = projection["center_index"]
        leaf_to_column = projection["leaf_to_column"]
    star = projection["kernel"]
    stability = kernel_stability_bound(selected_kernel, star, selected_targets, selected_scales)
    formula = star_formula_profile(
        star,
        selected_targets,
        center,
        leaf_to_column,
        selected_scales,
    )
    solved = solve_kernel(star, selected_targets)
    formula_matches_solver = F(formula["global_risk"]) == solved["lower"] == solved["upper"]

    maximum_observed_difference = F(0)
    subsets_checked = 0
    for order in range(1, len(selected_targets) + 1):
        for subset in combinations(range(len(selected_targets)), order):
            observed = solve_kernel(
                [selected_kernel[index] for index in subset],
                [selected_targets[index] for index in subset],
            )
            projected = solve_kernel(
                [star[index] for index in subset],
                [selected_targets[index] for index in subset],
            )
            if observed["gap"] != 0 or projected["gap"] != 0:
                raise ArithmeticError("verificação da estabilidade requer soluções exatas")
            maximum_observed_difference = max(
                maximum_observed_difference,
                abs(observed["lower"] - projected["lower"]),
            )
            subsets_checked += 1
    bound_verified = maximum_observed_difference <= stability["risk_radius"]
    return {
        "projection": {
            "full_family": full_family,
            "structural_obstruction": structural_obstruction,
            "original_indices": list(original_indices),
            "history_coverage": len(original_indices) / len(kernel),
            "center_index": original_indices[center],
            "leaf_to_column": {
                str(original_indices[key]): value for key, value in leaf_to_column.items()
            },
            "max_total_variation": fraction_text(projection["max_total_variation"]),
            "max_total_variation_float": float(projection["max_total_variation"]),
            "mean_total_variation": projection["mean_total_variation"],
            "center_mass_retained": fraction_text(projection["center_mass_retained"]),
            "center_mass_retained_float": float(projection["center_mass_retained"]),
            "center_weight_tradeoff": projection["center_weight_tradeoff"],
            "optimization_scope": "declared_constructive_projection_not_global_optimum",
        },
        "stability": {
            "target_diameter": fraction_text(stability["target_diameter"]),
            "loss_bound": fraction_text(stability["loss_bound"]),
            "risk_radius": fraction_text(stability["risk_radius"]),
            "risk_radius_float": float(stability["risk_radius"]),
            "collective_excess_radius": fraction_text(stability["collective_excess_radius"]),
            "collective_excess_radius_float": float(stability["collective_excess_radius"]),
            "subsets_checked": subsets_checked,
            "maximum_observed_risk_difference": fraction_text(maximum_observed_difference),
            "maximum_observed_risk_difference_float": float(maximum_observed_difference),
            "bound_verified": bound_verified,
        },
        "star_formula": formula,
        "formula_matches_general_solver": formula_matches_solver,
        "_projected_kernel": star,
    }
