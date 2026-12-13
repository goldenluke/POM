"""Construções exatas para cotas, complexidade e transferência de testemunhas.

O módulo reúne objetos usados nas extensões estruturais do perfil minimax:

* kernels de saídas pareadas associados a grafos;
* certificados exatos da família que satura a cota universal;
* formulação MILP do perfil esparso;
* dimensão pelo número de saídas ambíguas;
* cota de estabilidade para um prior fixado.

As identidades matemáticas são verificadas com Fraction sempre que não
dependem do solucionador MILP. A MILP é usada como algoritmo numérico e seus
valores são confrontados, nos testes, com certificados racionais.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations
from math import comb
from typing import Any, Iterable, Sequence

from pom_audit.general_kernel import (
    dual_bayes_certificate,
    normalize_problem,
    verify_minimax_certificate,
)


Edge = tuple[int, int]


def normalize_edges(histories: int, edges: Iterable[Edge]) -> tuple[Edge, ...]:
    if histories < 2:
        raise ValueError("são necessários ao menos dois históricos")
    normalized: set[Edge] = set()
    for raw_left, raw_right in edges:
        left, right = sorted((int(raw_left), int(raw_right)))
        if left == right or left < 0 or right >= histories:
            raise ValueError("aresta inválida")
        normalized.add((left, right))
    return tuple(sorted(normalized))


def graph_pair_kernel(
    histories: int,
    edges: Iterable[Edge],
    *,
    edge_scale: F | None = None,
) -> dict[str, Any]:
    """Kernel racional com uma saída compartilhada por aresta e saídas privadas."""

    normalized_edges = normalize_edges(histories, edges)
    scale = F(1, histories - 1) if edge_scale is None else F(edge_scale)
    if scale <= 0:
        raise ValueError("a escala das arestas deve ser positiva")
    targets = [F(index) for index in range(histories)]
    outputs = [
        {"kind": "edge", "edge": edge}
        for edge in normalized_edges
    ] + [
        {"kind": "private", "owner": index}
        for index in range(histories)
    ]
    kernel = [[F(0)] * len(outputs) for _ in range(histories)]
    for column, (left, right) in enumerate(normalized_edges):
        mass = scale / abs(targets[left] - targets[right])
        kernel[left][column] = mass
        kernel[right][column] = mass
    edge_columns = len(normalized_edges)
    for index, row in enumerate(kernel):
        used = sum(row, F(0))
        if used > 1:
            raise ValueError("massas compartilhadas excedem um em uma linha")
        row[edge_columns + index] = 1 - used
    normalize_problem(kernel, targets)
    return {
        "kernel": kernel,
        "targets": targets,
        "edges": normalized_edges,
        "edge_scale": scale,
        "outputs": outputs,
    }


def complete_pair_kernel(histories: int) -> dict[str, Any]:
    return graph_pair_kernel(histories, combinations(range(histories), 2))


def complete_power_pair_kernel(
    histories: int,
    power: int,
) -> dict[str, Any]:
    """Construção extremal para perdas de potência.

    A implementação usa expoentes inteiros para preservar aritmética
    racional. O argumento matemático vale para todo expoente real p >= 1.
    """

    if histories < 2:
        raise ValueError("são necessários ao menos dois históricos")
    if isinstance(power, bool) or int(power) != power or power < 1:
        raise ValueError("o expoente computacional deve ser inteiro e positivo")
    exponent = int(power)
    targets = [F(index) for index in range(histories)]
    edges = tuple(combinations(range(histories), 2))
    outputs = [
        {"kind": "edge", "edge": edge}
        for edge in edges
    ] + [
        {"kind": "private", "owner": index}
        for index in range(histories)
    ]
    kernel = [[F(0)] * len(outputs) for _ in range(histories)]
    for column, (left, right) in enumerate(edges):
        distance = abs(targets[left] - targets[right])
        mass = F(1, (histories - 1) * distance**exponent)
        kernel[left][column] = mass
        kernel[right][column] = mass
    edge_columns = len(edges)
    for index, row in enumerate(kernel):
        used = sum(row, F(0))
        if used > 1:
            raise ArithmeticError("a construção de potência excedeu massa unitária")
        row[edge_columns + index] = 1 - used
    normalize_problem(kernel, targets)
    return {
        "kernel": kernel,
        "targets": targets,
        "edges": edges,
        "outputs": outputs,
        "power": exponent,
    }


def power_subset_certificate(
    histories: int,
    subset: Sequence[int],
    power: int,
) -> dict[str, Any]:
    """Certifica o perfil extremal para uma potência inteira positiva."""

    problem = complete_power_pair_kernel(histories, power)
    exponent = problem["power"]
    selected = tuple(sorted(set(int(index) for index in subset)))
    if not selected or any(index < 0 or index >= histories for index in selected):
        raise ValueError("subfamília inválida")
    selected_set = set(selected)
    target_by_index = problem["targets"]
    decoder: list[F] = []
    for output in problem["outputs"]:
        if output["kind"] == "private":
            owner = output["owner"]
            decoder.append(target_by_index[owner] if owner in selected_set else F(0))
            continue
        left, right = output["edge"]
        left_selected = left in selected_set
        right_selected = right in selected_set
        if left_selected and right_selected:
            decoder.append((target_by_index[left] + target_by_index[right]) / 2)
        elif left_selected:
            decoder.append(target_by_index[left])
        elif right_selected:
            decoder.append(target_by_index[right])
        else:
            decoder.append(F(0))

    losses = []
    for index in selected:
        loss = sum(
            (
                problem["kernel"][index][output]
                * abs(decoder[output] - target_by_index[index]) ** exponent
                for output in range(len(decoder))
            ),
            F(0),
        )
        losses.append(loss)

    prior_mass = F(1, len(selected))
    column_values: list[F] = []
    for column, output in enumerate(problem["outputs"]):
        if output["kind"] == "private":
            column_values.append(F(0))
            continue
        left, right = output["edge"]
        if left not in selected_set or right not in selected_set:
            column_values.append(F(0))
            continue
        midpoint = (target_by_index[left] + target_by_index[right]) / 2
        value = prior_mass * problem["kernel"][left][column] * (
            abs(midpoint - target_by_index[left]) ** exponent
            + abs(midpoint - target_by_index[right]) ** exponent
        )
        column_values.append(value)

    expected = F(
        len(selected) - 1,
        (2**exponent) * (histories - 1),
    )
    primal = max(losses)
    dual = sum(column_values, F(0))
    if any(loss != expected for loss in losses) or primal != dual or dual != expected:
        raise ArithmeticError("certificado de potência não fechou gap racional zero")
    return {
        "histories": histories,
        "subset": selected,
        "power": exponent,
        "risk": expected,
        "decoder": decoder,
        "prior": [prior_mass] * len(selected),
        "losses": losses,
        "column_values": column_values,
        "primal": primal,
        "dual": dual,
        "gap": primal - dual,
        "optimal": True,
    }


def vector_profile_coefficient(
    order: int,
    larger_order: int,
    action_dimension: int,
) -> F:
    """Coeficiente universal para ações em dimensão finita."""

    if (
        isinstance(action_dimension, bool)
        or action_dimension < 1
        or order < action_dimension + 1
        or order > larger_order
    ):
        raise ValueError("parâmetros fora do domínio d+1 <= k <= m")
    return F(
        comb(order - 1, action_dimension),
        comb(larger_order - 1, action_dimension),
    )


def graph_dual_formula(
    prior: Sequence[F],
    edges: Sequence[Edge],
    edge_scale: F,
) -> F:
    masses = [F(value) for value in prior]
    if any(value < 0 for value in masses) or sum(masses, F(0)) != 1:
        raise ValueError("prior inválido")
    return F(edge_scale) * sum(
        (min(masses[left], masses[right]) for left, right in edges),
        F(0),
    )


def complete_subset_certificate(
    histories: int,
    subset: Sequence[int],
) -> dict[str, Any]:
    """Certifica S_J=(|J|-1)/(2(n-1)) na construção completa."""

    problem = complete_pair_kernel(histories)
    selected = tuple(sorted(set(int(index) for index in subset)))
    if not selected or any(index < 0 or index >= histories for index in selected):
        raise ValueError("subfamília inválida")
    local_index = {global_index: offset for offset, global_index in enumerate(selected)}
    sub_kernel = [problem["kernel"][index] for index in selected]
    sub_targets = [problem["targets"][index] for index in selected]
    decoder: list[F] = []
    for output in problem["outputs"]:
        if output["kind"] == "private":
            owner = output["owner"]
            decoder.append(problem["targets"][owner] if owner in local_index else F(0))
            continue
        left, right = output["edge"]
        left_selected = left in local_index
        right_selected = right in local_index
        if left_selected and right_selected:
            decoder.append((problem["targets"][left] + problem["targets"][right]) / 2)
        elif left_selected:
            decoder.append(problem["targets"][left])
        elif right_selected:
            decoder.append(problem["targets"][right])
        else:
            decoder.append(F(0))
    prior = [F(1, len(selected))] * len(selected)
    certificate = verify_minimax_certificate(
        sub_kernel,
        sub_targets,
        decoder,
        prior,
    )
    expected = F(len(selected) - 1, 2 * (histories - 1))
    if not certificate["optimal"] or certificate["lower"] != expected:
        raise ArithmeticError("certificado extremal não fechou gap zero")
    return {
        "histories": histories,
        "subset": selected,
        "risk": expected,
        "decoder": decoder,
        "prior": prior,
        "certificate": certificate,
    }


def maximum_clique_size(histories: int, edges: Iterable[Edge]) -> int:
    edge_set = set(normalize_edges(histories, edges))
    for size in range(histories, 0, -1):
        for subset in combinations(range(histories), size):
            if all(tuple(sorted(edge)) in edge_set for edge in combinations(subset, 2)):
                return size
    raise ArithmeticError("todo grafo finito possui clique unitária")


def graph_threshold_has_clique(
    histories: int,
    edges: Iterable[Edge],
    order: int,
) -> bool:
    if order < 1 or order > histories:
        raise ValueError("ordem fora do intervalo")
    return maximum_clique_size(histories, edges) >= order


def ambiguous_output_count(
    kernel: Sequence[Sequence[F]],
    targets: Sequence[F],
) -> int:
    rational_kernel, rational_targets, _ = normalize_problem(kernel, targets)
    outputs = len(rational_kernel[0])
    ambiguous = 0
    for output in range(outputs):
        produced_targets = {
            rational_targets[index]
            for index in range(len(rational_targets))
            if rational_kernel[index][output] > 0
        }
        ambiguous += len(produced_targets) >= 2
    return ambiguous


def helly_critical_order_bound(
    kernel: Sequence[Sequence[F]],
    targets: Sequence[F],
) -> int:
    return min(len(targets), ambiguous_output_count(kernel, targets) + 1)


def total_variation(left: Sequence[F], right: Sequence[F]) -> F:
    if len(left) != len(right):
        raise ValueError("distribuições com alfabetos incompatíveis")
    left_f = [F(value) for value in left]
    right_f = [F(value) for value in right]
    if (
        any(value < 0 for value in (*left_f, *right_f))
        or sum(left_f, F(0)) != 1
        or sum(right_f, F(0)) != 1
    ):
        raise ValueError("distribuições inválidas")
    return sum((abs(a - b) for a, b in zip(left_f, right_f)), F(0)) / 2


def fixed_prior_stability_bound(
    kernel: Sequence[Sequence[F]],
    targets: Sequence[F],
    modified_kernel: Sequence[Sequence[F]],
    modified_targets: Sequence[F],
    prior: Sequence[F],
    scales: Sequence[F] | None = None,
) -> dict[str, Any]:
    """Verifica a cota de estabilidade entre dois problemas alinhados."""

    left_kernel, left_targets, left_scales = normalize_problem(
        kernel, targets, scales
    )
    right_kernel, right_targets, right_scales = normalize_problem(
        modified_kernel,
        modified_targets,
        scales,
    )
    if left_scales != right_scales or len(left_kernel[0]) != len(right_kernel[0]):
        raise ValueError("problemas sem alinhamento de escalas ou alfabeto")
    rational_prior = [F(value) for value in prior]
    if len(rational_prior) != len(left_targets):
        raise ValueError("prior incompatível")
    common_low = min((*left_targets, *right_targets))
    common_high = max((*left_targets, *right_targets))
    diameter = common_high - common_low
    epsilon = sum(
        (
            rational_prior[index]
            / left_scales[index]
            * (
                abs(left_targets[index] - right_targets[index])
                + diameter
                * total_variation(left_kernel[index], right_kernel[index])
            )
            for index in range(len(left_targets))
        ),
        F(0),
    )
    left_value = dual_bayes_certificate(
        left_kernel,
        left_targets,
        rational_prior,
        left_scales,
    )["value"]
    right_value = dual_bayes_certificate(
        right_kernel,
        right_targets,
        rational_prior,
        right_scales,
    )["value"]
    difference = abs(left_value - right_value)
    if difference > epsilon:
        raise ArithmeticError("cota de estabilidade violada")
    return {
        "original_value": left_value,
        "modified_value": right_value,
        "absolute_difference": difference,
        "epsilon": epsilon,
        "diameter": diameter,
        "bound_verified": True,
    }


def profile_milp_value(
    kernel: Sequence[Sequence[F]],
    targets: Sequence[F],
    order: int,
    scales: Sequence[F] | None = None,
) -> dict[str, Any]:
    """Resolve numericamente a formulação MILP exata de O_k."""

    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp

    rational_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    histories = len(rational_targets)
    outputs = len(rational_kernel[0])
    if order < 1 or order > histories:
        raise ValueError("ordem fora do intervalo")
    variables = 2 * histories + outputs
    objective = np.zeros(variables)
    objective[2 * histories :] = -1.0
    lower_bounds = np.zeros(variables)
    upper_bounds = np.full(variables, np.inf)
    upper_bounds[: 2 * histories] = 1.0
    integrality = np.zeros(variables, dtype=int)
    integrality[histories : 2 * histories] = 1

    rows: list[list[float]] = []
    lower: list[float] = []
    upper: list[float] = []

    simplex = [0.0] * variables
    for index in range(histories):
        simplex[index] = 1.0
    rows.append(simplex)
    lower.append(1.0)
    upper.append(1.0)

    support = [0.0] * variables
    for index in range(histories, 2 * histories):
        support[index] = 1.0
    rows.append(support)
    lower.append(-np.inf)
    upper.append(float(order))

    for index in range(histories):
        linking = [0.0] * variables
        linking[index] = 1.0
        linking[histories + index] = -1.0
        rows.append(linking)
        lower.append(-np.inf)
        upper.append(0.0)

    for output in range(outputs):
        for candidate_target in rational_targets:
            hypograph = [0.0] * variables
            for index in range(histories):
                hypograph[index] = -float(
                    rational_kernel[index][output]
                    / rational_scales[index]
                    * abs(candidate_target - rational_targets[index])
                )
            hypograph[2 * histories + output] = 1.0
            rows.append(hypograph)
            lower.append(-np.inf)
            upper.append(0.0)

    result = milp(
        c=objective,
        integrality=integrality,
        bounds=Bounds(lower_bounds, upper_bounds),
        constraints=LinearConstraint(
            np.asarray(rows),
            np.asarray(lower),
            np.asarray(upper),
        ),
        options={"presolve": True},
    )
    if not result.success or result.x is None:
        raise ArithmeticError(f"MILP não resolvida: {result.message}")
    return {
        "value": -float(result.fun),
        "prior": result.x[:histories].tolist(),
        "selectors": result.x[histories : 2 * histories].tolist(),
        "contributions": result.x[2 * histories :].tolist(),
        "status": int(result.status),
        "message": str(result.message),
    }
