"""Construções exatas para cotas, complexidade e transferência de testemunhas.

O módulo reúne objetos usados nas extensões estruturais do perfil minimax:

* kernels de saídas pareadas associados a grafos;
* certificados exatos da família que satura a cota universal;
* realização inversa ampliada por blocos extremais;
* exemplos métricos para a constante pareada e sua limitação global;
* restrições de densidade em grafos ponderados com cardinalidade exata;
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

from .kernel_finito import (
    dual_bayes_certificate,
    normalize_problem,
    verify_minimax_certificate,
    weighted_median_solution,
)


Edge = tuple[int, int]
WeightedEdge = tuple[int, int, F]
WeightedHyperedge = tuple[tuple[int, ...], F]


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


def weighted_graph_pair_kernel(
    histories: int,
    edges: Iterable[tuple[int, int, F]],
) -> dict[str, Any]:
    """Kernel pareado racional associado a um grafo ponderado não negativo."""

    if histories < 1:
        raise ValueError("é necessário ao menos um histórico")
    normalized: list[WeightedEdge] = []
    incident = [F(0)] * histories
    for raw_left, raw_right, raw_weight in edges:
        left, right = sorted((int(raw_left), int(raw_right)))
        weight = F(raw_weight)
        if left == right or left < 0 or right >= histories or weight < 0:
            raise ValueError("aresta ponderada inválida")
        if weight == 0:
            continue
        normalized.append((left, right, weight))
        incident[left] += weight
        incident[right] += weight
    spacing = max([F(1), *incident])
    targets = [spacing * index for index in range(histories)]
    outputs = [
        {"kind": "edge", "edge": (left, right), "weight": weight}
        for left, right, weight in normalized
    ] + [
        {"kind": "private", "owner": index}
        for index in range(histories)
    ]
    kernel = [[F(0)] * len(outputs) for _ in range(histories)]
    for column, (left, right, weight) in enumerate(normalized):
        mass = weight / abs(targets[left] - targets[right])
        kernel[left][column] = mass
        kernel[right][column] = mass
    edge_columns = len(normalized)
    for index, row in enumerate(kernel):
        used = sum(row, F(0))
        if used > 1:
            raise ArithmeticError("massas ponderadas excedem um em uma linha")
        row[edge_columns + index] = 1 - used
    normalize_problem(kernel, targets)
    return {
        "kernel": kernel,
        "targets": targets,
        "edges": tuple(normalized),
        "outputs": outputs,
        "spacing": spacing,
    }


def weighted_vertex_graph_kernel(
    vertex_weights: Sequence[F],
    edges: Iterable[tuple[int, int, F]],
) -> dict[str, Any]:
    """Realiza uma densidade gráfica com pesos positivos nos vértices.

    Para cada aresta ``{i,j}``, a contribuição dual é
    ``W_ij min(lambda_i/p_i, lambda_j/p_j)``. O espaçamento dos alvos é
    escolhido exatamente grande o bastante para completar cada linha com uma
    saída privada.
    """

    weights = [F(value) for value in vertex_weights]
    histories = len(weights)
    if histories < 1 or any(value <= 0 for value in weights):
        raise ValueError("os pesos dos vértices devem ser estritamente positivos")
    aggregated: dict[Edge, F] = {}
    for raw_left, raw_right, raw_weight in edges:
        left, right = sorted((int(raw_left), int(raw_right)))
        weight = F(raw_weight)
        if left == right or left < 0 or right >= histories or weight < 0:
            raise ValueError("aresta ponderada inválida")
        aggregated[(left, right)] = aggregated.get((left, right), F(0)) + weight
    normalized = tuple(
        (left, right, weight)
        for (left, right), weight in sorted(aggregated.items())
        if weight > 0
    )
    incident = [F(0)] * histories
    for left, right, weight in normalized:
        incident[left] += weight
        incident[right] += weight
    spacing = max([F(1), *(incident[i] / weights[i] for i in range(histories))])
    targets = [spacing * index for index in range(histories)]
    outputs = [
        {"kind": "edge", "edge": (left, right), "weight": weight}
        for left, right, weight in normalized
    ] + [
        {"kind": "private", "owner": index}
        for index in range(histories)
    ]
    kernel = [[F(0)] * len(outputs) for _ in range(histories)]
    for column, (left, right, weight) in enumerate(normalized):
        distance = abs(targets[left] - targets[right])
        kernel[left][column] = weight / (weights[left] * distance)
        kernel[right][column] = weight / (weights[right] * distance)
    edge_columns = len(normalized)
    for index, row in enumerate(kernel):
        used = sum(row, F(0))
        if used > 1:
            raise ArithmeticError("o espaçamento não tornou o kernel estocástico")
        row[edge_columns + index] = 1 - used
    normalize_problem(kernel, targets)
    return {
        "kernel": kernel,
        "targets": targets,
        "vertex_weights": weights,
        "edges": normalized,
        "outputs": outputs,
        "spacing": spacing,
    }


def weighted_vertex_density_profile(
    vertex_weights: Sequence[F],
    edges: Iterable[tuple[int, int, F]],
) -> list[F]:
    """Perfil acumulado da densidade ``W(J)/p(J)`` em aritmética exata."""

    weights = [F(value) for value in vertex_weights]
    histories = len(weights)
    if histories < 1 or any(value <= 0 for value in weights):
        raise ValueError("pesos de vértices inválidos")
    edge_weights: dict[Edge, F] = {}
    for raw_left, raw_right, raw_weight in edges:
        left, right = sorted((int(raw_left), int(raw_right)))
        weight = F(raw_weight)
        if left == right or left < 0 or right >= histories or weight < 0:
            raise ValueError("aresta ponderada inválida")
        edge_weights[(left, right)] = edge_weights.get((left, right), F(0)) + weight
    profile: list[F] = []
    cumulative = F(0)
    for order in range(1, histories + 1):
        for subset in combinations(range(histories), order):
            numerator = sum(
                (edge_weights.get((left, right), F(0))
                 for left, right in combinations(subset, 2)),
                F(0),
            )
            denominator = sum((weights[index] for index in subset), F(0))
            cumulative = max(cumulative, numerator / denominator)
        profile.append(cumulative)
    return profile


def weighted_hypergraph_density_profile(
    vertex_weights: Sequence[F],
    hyperedges: Iterable[WeightedHyperedge],
) -> list[F]:
    """Perfil de densidade de um hipergrafo uniforme ponderado."""

    weights = [F(value) for value in vertex_weights]
    histories = len(weights)
    if histories < 1 or any(value <= 0 for value in weights):
        raise ValueError("pesos de vértices inválidos")
    aggregated: dict[tuple[int, ...], F] = {}
    uniformity: int | None = None
    for raw_vertices, raw_weight in hyperedges:
        vertices = tuple(sorted(set(int(index) for index in raw_vertices)))
        weight = F(raw_weight)
        if (
            not vertices
            or any(index < 0 or index >= histories for index in vertices)
            or weight < 0
        ):
            raise ValueError("hiperaresta ponderada inválida")
        if uniformity is None:
            uniformity = len(vertices)
        elif len(vertices) != uniformity:
            raise ValueError("o hipergrafo deve ser uniforme")
        aggregated[vertices] = aggregated.get(vertices, F(0)) + weight
    profile: list[F] = []
    cumulative = F(0)
    for order in range(1, histories + 1):
        for subset in combinations(range(histories), order):
            selected = set(subset)
            numerator = sum(
                (weight for edge, weight in aggregated.items()
                 if set(edge) <= selected),
                F(0),
            )
            denominator = sum((weights[index] for index in subset), F(0))
            cumulative = max(cumulative, numerator / denominator)
        profile.append(cumulative)
    return profile


def five_history_weighted_profile() -> dict[str, Any]:
    """Kernel racional que realiza exatamente ``(0,1,2,2,8/3)``."""

    vertex_weights = [F(1, 9), F(1, 9), F(1, 9), F(1, 3), F(1, 3)]
    edges = [
        (left, right, F(2, 3) if (left, right) == (3, 4) else F(2, 9))
        for left, right in combinations(range(5), 2)
    ]
    expected = [F(0), F(1), F(2), F(2), F(8, 3)]
    density = weighted_vertex_density_profile(vertex_weights, edges)
    if density != expected:
        raise ArithmeticError("a construção de cinco históricos não fechou")
    return {
        **weighted_vertex_graph_kernel(vertex_weights, edges),
        "expected_profile": expected,
    }


def extended_profile_is_admissible(values: Sequence[F]) -> bool:
    """Condições necessárias e suficientes de realizabilidade ampliada."""

    profile = [F(value) for value in values]
    if not profile or profile[0] != 0 or any(value < 0 for value in profile):
        return False
    if any(left > right for left, right in zip(profile, profile[1:])):
        return False
    return all(
        profile[order - 1]
        >= F(order - 1, larger - 1) * profile[larger - 1]
        for order in range(2, len(profile) + 1)
        for larger in range(order, len(profile) + 1)
    )


def extremal_block_envelope(values: Sequence[F], order: int) -> F:
    """Envelope dos perfis de blocos completos que realiza a sequência."""

    profile = [F(value) for value in values]
    if not extended_profile_is_admissible(profile):
        raise ValueError("sequência não admissível")
    if order < 1:
        raise ValueError("a ordem deve ser positiva")
    if order == 1 or len(profile) == 1:
        return F(0)
    terms = [
        value * F(min(order, block_order) - 1, block_order - 1)
        for block_order, value in enumerate(profile[1:], 2)
    ]
    return max(terms, default=F(0))


def inverse_extremal_block_kernel(values: Sequence[F]) -> dict[str, Any]:
    """Constrói o kernel inverso por união disjunta de blocos extremais."""

    profile = [F(value) for value in values]
    if not extended_profile_is_admissible(profile):
        raise ValueError("sequência não admissível")
    blocks: list[dict[str, Any]] = []
    weighted_edges: list[WeightedEdge] = []
    offset = 0
    for block_order, value in enumerate(profile[1:], 2):
        vertices = tuple(range(offset, offset + block_order))
        edge_weight = F(2) * value / (block_order - 1)
        for left, right in combinations(vertices, 2):
            weighted_edges.append((left, right, edge_weight))
        blocks.append(
            {
                "order": block_order,
                "value": value,
                "vertices": vertices,
                "edge_weight": edge_weight,
            }
        )
        offset += block_order
    problem = weighted_graph_pair_kernel(offset or 1, weighted_edges)
    expected = [
        extremal_block_envelope(profile, order)
        for order in range(1, (offset or 1) + 1)
    ]
    return {
        **problem,
        "requested_profile": profile,
        "expected_profile": expected,
        "blocks": tuple(blocks),
        "expanded_histories": offset or 1,
    }


def weighted_exact_density_profile(
    histories: int,
    edges: Iterable[tuple[int, int, F]],
) -> list[F]:
    """Densidade induzida máxima com cardinalidade exatamente k."""

    if histories < 1:
        raise ValueError("é necessário ao menos um vértice")
    weights: dict[Edge, F] = {}
    for raw_left, raw_right, raw_weight in edges:
        left, right = sorted((int(raw_left), int(raw_right)))
        weight = F(raw_weight)
        if left == right or left < 0 or right >= histories or weight < 0:
            raise ValueError("aresta ponderada inválida")
        weights[(left, right)] = weights.get((left, right), F(0)) + weight
    result: list[F] = []
    for order in range(1, histories + 1):
        best = F(0)
        for subset in combinations(range(histories), order):
            induced = sum(
                (weights.get(tuple(sorted(edge)), F(0)) for edge in combinations(subset, 2)),
                F(0),
            )
            best = max(best, induced / order)
        result.append(best)
    return result


def metric_pair_sharp_example(size: int) -> dict[str, Any]:
    """Exemplo equilateral que satura c <= 2P no sanduíche métrico."""

    if size < 2:
        raise ValueError("o exemplo exige ao menos dois pontos")
    weights = [F(1, size)] * size
    distances = [
        [F(0) if left == right else F(1) for right in range(size)]
        for left in range(size)
    ]
    bayes = F(size - 1, size)
    pair = F(size - 1, 2 * size)
    return {
        "weights": weights,
        "distances": distances,
        "bayes": bayes,
        "pair": pair,
        "ratio": pair / bayes,
    }


def metric_scalar_counterexample() -> dict[str, Any]:
    """Perfil métrico primal (0, 1/2, 1/2, 1) sem dualidade global."""

    targets = tuple(("target", index) for index in range(4))
    centers = tuple(
        ("center", frozenset(subset))
        for size in (2, 3)
        for subset in combinations(range(4), size)
    )
    actions = targets + centers

    def distance(left: tuple[str, Any], right: tuple[str, Any]) -> F:
        if left == right:
            return F(0)
        if left[0] == "target" and right[0] == "target":
            return F(1)
        if left[0] == "center" and right[0] == "center":
            return F(1)
        center, target = (left, right) if left[0] == "center" else (right, left)
        return F(1, 2) if target[1] in center[1] else F(1)

    for left in actions:
        for middle in actions:
            for right in actions:
                if distance(left, right) > distance(left, middle) + distance(middle, right):
                    raise ArithmeticError("a construção não definiu uma métrica")
    profile = [F(0)]
    for order in range(2, 5):
        worst = F(0)
        for subset in combinations(targets, order):
            radius = min(
                max(distance(action, target) for target in subset)
                for action in actions
            )
            worst = max(worst, radius)
        profile.append(worst)
    dual_upper = F(3, 4)
    if profile != [F(0), F(1, 2), F(1, 2), F(1)]:
        raise ArithmeticError("o contraexemplo métrico não fechou")
    return {
        "targets": targets,
        "centers": centers,
        "profile": profile,
        "scalar_required_order_3": F(2, 3) * profile[3],
        "duality_upper_bound": dual_upper,
        "global_primal": profile[3],
    }


def binary_star_kernel(center_weights: Sequence[F]) -> dict[str, Any]:
    """Estrela binária: centro de alvo zero e folhas de alvo um."""

    weights = [F(value) for value in center_weights]
    if not weights or any(value < 0 for value in weights):
        raise ValueError("massas centrais inválidas")
    total = sum(weights, F(0))
    if total > 1:
        raise ValueError("a massa central excede um")
    leaves = len(weights)
    kernel = [[F(0)] * (leaves + 1) for _ in range(leaves + 1)]
    for leaf, weight in enumerate(weights):
        kernel[0][leaf] = weight
        kernel[leaf + 1][leaf] = 1
    kernel[0][-1] = 1 - total
    targets = [F(0)] + [F(1)] * leaves
    normalize_problem(kernel, targets)
    return {
        "kernel": kernel,
        "targets": targets,
        "weights": weights,
        "center_private_output": leaves,
    }


def binary_star_profile(center_weights: Sequence[F]) -> dict[str, Any]:
    """Perfil fechado e ordem crítica de uma estrela binária heterogênea."""

    problem = binary_star_kernel(center_weights)
    ordered = sorted(problem["weights"], reverse=True)
    prefix = F(0)
    risks = [F(0)]
    for order in range(2, len(ordered) + 2):
        prefix += ordered[order - 2]
        risks.append(prefix / (1 + prefix))
    global_risk = risks[-1]
    critical_order = next(
        order for order, risk in enumerate(risks, 1) if risk == global_risk
    )
    return {
        **problem,
        "profile": risks,
        "global_risk": global_risk,
        "critical_order": critical_order,
    }


def critical_order_instability_example(histories: int, eta: F) -> dict[str, Any]:
    """Perturbação TV arbitrária que muda a ordem crítica de 2 para n."""

    if histories < 3:
        raise ValueError("são necessários ao menos três históricos")
    perturbation = F(eta)
    if not 0 < perturbation < 1:
        raise ValueError("eta deve pertencer a (0,1)")
    leaves = histories - 1
    concentrated = [F(1)] + [F(0)] * (leaves - 1)
    spread = [F(1) - perturbation] + [
        perturbation / (leaves - 1)
    ] * (leaves - 1)
    left = binary_star_profile(concentrated)
    right = binary_star_profile(spread)
    variation = sum(
        (abs(a - b) for a, b in zip(concentrated, spread)), F(0)
    ) / 2
    if (
        variation != perturbation
        or left["global_risk"] != F(1, 2)
        or right["global_risk"] != F(1, 2)
        or left["critical_order"] != 2
        or right["critical_order"] != histories
    ):
        raise ArithmeticError("o exemplo de instabilidade não fechou")
    return {
        "concentrated": left,
        "perturbed": right,
        "total_variation": variation,
    }


def apply_postprocessing(
    kernel: Sequence[Sequence[F]],
    postprocessing: Sequence[Sequence[F]],
) -> list[list[F]]:
    """Compõe exatamente um kernel com um pós-processamento estocástico."""

    rational_kernel = [[F(value) for value in row] for row in kernel]
    rational_post = [[F(value) for value in row] for row in postprocessing]
    if not rational_kernel or not rational_post:
        raise ValueError("matriz vazia")
    outputs = len(rational_kernel[0])
    if any(len(row) != outputs for row in rational_kernel):
        raise ValueError("kernel retangular inválido")
    if len(rational_post) != outputs:
        raise ValueError("dimensões incompatíveis")
    target_outputs = len(rational_post[0])
    if target_outputs == 0 or any(
        len(row) != target_outputs
        or any(value < 0 for value in row)
        or sum(row, F(0)) != 1
        for row in rational_post
    ):
        raise ValueError("pós-processamento não estocástico")
    return [
        [
            sum(
                (
                    rational_kernel[history][output]
                    * rational_post[output][target]
                    for output in range(outputs)
                ),
                F(0),
            )
            for target in range(target_outputs)
        ]
        for history in range(len(rational_kernel))
    ]


def critical_order_garbling_examples(histories: int) -> dict[str, Any]:
    """Garblings determinísticos que reduzem e aumentam a ordem crítica."""

    if histories < 3:
        raise ValueError("são necessários ao menos três históricos")
    leaves = histories - 1
    uniform = binary_star_profile([F(1, leaves)] * leaves)

    merge_all = [[F(1)] for _ in range(leaves + 1)]
    merged_kernel = apply_postprocessing(uniform["kernel"], merge_all)

    refined_outputs = 1 + 2 * (leaves - 1)
    refined = [[F(0)] * refined_outputs for _ in range(histories)]
    refined[0][0] = F(1, leaves)
    refined[1][0] = 1
    refined_to_uniform = [[F(0)] * (leaves + 1) for _ in range(refined_outputs)]
    refined_to_uniform[0][0] = 1
    for leaf in range(1, leaves):
        center_output = 1 + 2 * (leaf - 1)
        leaf_output = center_output + 1
        refined[0][center_output] = F(1, leaves)
        refined[leaf + 1][leaf_output] = 1
        refined_to_uniform[center_output][leaf] = 1
        refined_to_uniform[leaf_output][leaf] = 1
    refined_composed = apply_postprocessing(refined, refined_to_uniform)
    if refined_composed != uniform["kernel"]:
        raise ArithmeticError("o garbling de aumento não recompôs a estrela")
    return {
        "targets": uniform["targets"],
        "uniform_kernel": uniform["kernel"],
        "uniform_critical_order": histories,
        "merge_all": merge_all,
        "merged_kernel": merged_kernel,
        "merged_critical_order": 2,
        "refined_kernel": refined,
        "refined_to_uniform": refined_to_uniform,
        "refined_critical_order": 2,
    }


def bayes_pair_graph(
    kernel: Sequence[Sequence[F]],
    targets: Sequence[F],
    prior: Sequence[F],
    scales: Sequence[F] | None = None,
) -> dict[str, Any]:
    """Decompõe uma única perda de Bayes em um grafo pareado certificado."""

    rational_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    rational_prior = [F(value) for value in prior]
    histories = len(rational_targets)
    if (
        len(rational_prior) != histories
        or any(value < 0 for value in rational_prior)
        or sum(rational_prior, F(0)) != 1
    ):
        raise ValueError("prior inválido")
    graph = [[F(0)] * histories for _ in range(histories)]
    column_values: list[F] = []
    for output in range(len(rational_kernel[0])):
        masses = [
            rational_prior[index]
            * rational_kernel[index][output]
            / rational_scales[index]
            for index in range(histories)
        ]
        solution = weighted_median_solution(rational_targets, masses)
        median = solution["median"]
        left = [[index, masses[index]] for index in range(histories)
                if rational_targets[index] < median and masses[index] > 0]
        right = [[index, masses[index]] for index in range(histories)
                 if rational_targets[index] > median and masses[index] > 0]
        middle = [[index, masses[index]] for index in range(histories)
                  if rational_targets[index] == median and masses[index] > 0]

        def pair_pools(first: list[list[Any]], second: list[list[Any]]) -> None:
            left_index = right_index = 0
            while left_index < len(first) and right_index < len(second):
                amount = min(first[left_index][1], second[right_index][1])
                i = int(first[left_index][0])
                j = int(second[right_index][0])
                contribution = amount * abs(rational_targets[i] - rational_targets[j])
                graph[i][j] += contribution
                graph[j][i] += contribution
                first[left_index][1] -= amount
                second[right_index][1] -= amount
                if first[left_index][1] == 0:
                    left_index += 1
                if second[right_index][1] == 0:
                    right_index += 1

        pair_pools(left, right)
        pair_pools([entry for entry in left if entry[1] > 0], middle)
        pair_pools([entry for entry in right if entry[1] > 0], middle)
        if any(entry[1] != 0 for entry in left + right):
            raise ArithmeticError("fluxo pareado incompleto")
        column_values.append(solution["value"])
    edge_value = sum(
        (graph[left][right] for left in range(histories)
         for right in range(left + 1, histories)),
        F(0),
    )
    bayes = sum(column_values, F(0))
    if edge_value != bayes:
        raise ArithmeticError("o grafo não reproduziu a perda de Bayes")
    return {
        "graph": graph,
        "bayes_value": bayes,
        "column_values": column_values,
        "prior": rational_prior,
    }


def scalar_profile_graph_envelope(
    kernel: Sequence[Sequence[F]],
    targets: Sequence[F],
    scales: Sequence[F] | None = None,
) -> dict[str, Any]:
    """Representa exatamente um perfil escalar por um envelope de grafos.

    Um grafo é extraído de um prior ótimo para cada ordem. Os pesos dos
    vértices são as massas positivas desse prior, e as arestas são os fluxos
    pareados de sua perda de Bayes.
    """

    from .perfil import exact_obstruction_profile

    rational_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    exact = exact_obstruction_profile(
        rational_kernel, rational_targets, rational_scales
    )
    target_profile = [row["risk"] for row in exact["rows"]]
    histories = len(rational_targets)
    graphs: list[dict[str, Any]] = []
    for profile_order in range(2, histories + 1):
        row = exact["rows"][profile_order - 1]
        support = tuple(row["witness"])
        local_prior = [F(value) for value in row["witness_prior"]]
        expanded_prior = [F(0)] * histories
        for index, value in zip(support, local_prior):
            expanded_prior[index] = value
        decomposition = bayes_pair_graph(
            rational_kernel,
            rational_targets,
            expanded_prior,
            rational_scales,
        )
        positive = tuple(index for index in support if expanded_prior[index] > 0)
        remap = {index: local for local, index in enumerate(positive)}
        graph_edges = [
            (remap[left], remap[right], decomposition["graph"][left][right])
            for left, right in combinations(positive, 2)
            if decomposition["graph"][left][right] > 0
        ]
        graph_profile = weighted_vertex_density_profile(
            [expanded_prior[index] for index in positive], graph_edges
        )
        padded_profile = graph_profile + [graph_profile[-1]] * (histories - len(graph_profile))
        if any(
            graph_value > target_value
            for graph_value, target_value in zip(padded_profile, target_profile)
        ):
            raise ArithmeticError("um grafo do envelope excedeu o perfil original")
        if padded_profile[profile_order - 1] != target_profile[profile_order - 1]:
            raise ArithmeticError("o grafo não atingiu a ordem que deveria representar")
        graphs.append(
            {
                "profile_order": profile_order,
                "support": positive,
                "vertex_weights": [expanded_prior[index] for index in positive],
                "edges": graph_edges,
                "profile": padded_profile,
                "bayes_value": decomposition["bayes_value"],
            }
        )
    envelope = [
        max((graph["profile"][order] for graph in graphs), default=F(0))
        for order in range(histories)
    ]
    if envelope != target_profile:
        raise ArithmeticError("o envelope gráfico não reproduziu o perfil")
    return {
        "target_profile": target_profile,
        "envelope_profile": envelope,
        "graphs": graphs,
        "verified": True,
    }


def compress_prior_by_pair_graph(
    kernel: Sequence[Sequence[F]],
    targets: Sequence[F],
    prior: Sequence[F],
    scales: Sequence[F] | None = None,
) -> dict[str, Any]:
    """Comprime todas as ordens após construir uma única decomposição pareada."""

    rational_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    rational_prior = [F(value) for value in prior]
    decomposition = bayes_pair_graph(
        rational_kernel, rational_targets, rational_prior, rational_scales
    )
    support = {index for index, value in enumerate(rational_prior) if value > 0}
    initial_order = len(support)
    if initial_order < 2:
        raise ValueError("a compressão exige suporte de tamanho ao menos dois")
    initial_value = decomposition["bayes_value"]
    graph = decomposition["graph"]
    chain: list[dict[str, Any]] = []

    def record(current: set[int], require_guarantee: bool = True) -> dict[str, Any]:
        mass = sum((rational_prior[index] for index in current), F(0))
        edge_value = sum(
            (graph[left][right] for left, right in combinations(sorted(current), 2)),
            F(0),
        )
        bound = edge_value / mass
        compressed = [
            rational_prior[index] / mass if index in current else F(0)
            for index in range(len(rational_prior))
        ]
        actual = dual_bayes_certificate(
            rational_kernel, rational_targets, compressed, rational_scales
        )["value"]
        guarantee = F(len(current) - 1, initial_order - 1) * initial_value
        if actual < bound:
            raise ArithmeticError("o fluxo retido não fornece um limite dual válido")
        if require_guarantee and bound < guarantee:
            raise ArithmeticError("a compressão gráfica violou sua garantia")
        return {
            "order": len(current),
            "support": tuple(sorted(current)),
            "prior": compressed,
            "graph_bound": bound,
            "actual_bayes": actual,
            "guarantee": guarantee,
        }

    current = set(support)
    chain.append(record(current))
    while len(current) > 2:
        candidates = []
        for removed in sorted(current):
            candidate = current - {removed}
            row = record(candidate, require_guarantee=False)
            candidates.append((row["graph_bound"], -removed, candidate, row))
        _, _, current, selected = max(candidates, key=lambda item: (item[0], item[1]))
        if selected["graph_bound"] < selected["guarantee"]:
            raise ArithmeticError("nenhuma remoção satisfez a garantia gráfica")
        chain.append(selected)
    return {
        **decomposition,
        "initial_support": tuple(sorted(support)),
        "chain": chain,
    }


def merge_kernel_columns(
    kernel: Sequence[Sequence[F]], left: int, right: int
) -> list[list[F]]:
    """Funde duas colunas, preservando a ordem das demais."""

    rows = [[F(value) for value in row] for row in kernel]
    if not rows or any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("kernel retangular inválido")
    if left == right or not 0 <= left < len(rows[0]) or not 0 <= right < len(rows[0]):
        raise ValueError("colunas inválidas")
    first, second = sorted((left, right))
    return [
        row[:first] + [row[first] + row[second]]
        + row[first + 1:second] + row[second + 1:]
        for row in rows
    ]


def bayes_preserving_fusion_characterization(
    kernel: Sequence[Sequence[F]],
    targets: Sequence[F],
    left: int,
    right: int,
    scales: Sequence[F] | None = None,
) -> dict[str, Any]:
    """Caracteriza fusões que preservam B(lambda) para todo prior."""

    rational_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    if left == right or not 0 <= left < len(rational_kernel[0]) or not 0 <= right < len(rational_kernel[0]):
        raise ValueError("colunas inválidas")
    column_left = [row[left] for row in rational_kernel]
    column_right = [row[right] for row in rational_kernel]
    if not any(column_left) or not any(column_right):
        raise ValueError("a caracterização supõe colunas não nulas")
    pair_determinants = {
        (i, j): column_left[i] * column_right[j] - column_right[i] * column_left[j]
        for i, j in combinations(range(len(rational_targets)), 2)
        if rational_targets[i] != rational_targets[j]
    }
    pairwise_condition = all(value == 0 for value in pair_determinants.values())

    pivot = next(index for index, value in enumerate(column_right) if value > 0)
    alpha = column_left[pivot] / column_right[pivot]
    proportional = alpha > 0 and all(
        column_left[index] == alpha * column_right[index]
        for index in range(len(column_left))
    )
    left_target_set = {
        rational_targets[index] for index, value in enumerate(column_left) if value > 0
    }
    right_target_set = {
        rational_targets[index] for index, value in enumerate(column_right) if value > 0
    }
    same_nonambiguous_target = (
        len(left_target_set) == 1
        and left_target_set == right_target_set
    )
    characterization = proportional or same_nonambiguous_target
    if pairwise_condition != characterization:
        raise ArithmeticError("a caracterização pareada não fechou")
    return {
        "preserves_all_bayes_values": characterization,
        "proportional": proportional,
        "proportionality_factor": alpha if proportional else None,
        "same_nonambiguous_target": same_nonambiguous_target,
        "pair_determinants": pair_determinants,
        "merged_kernel": merge_kernel_columns(rational_kernel, left, right),
        "scales": rational_scales,
    }


def exact_three_history_profile_kernel(a: F, b: F) -> dict[str, Any]:
    """Realiza exatamente o perfil (0,a,b) com três históricos."""

    pair_value, global_value = F(a), F(b)
    if not 0 <= pair_value <= global_value <= 2 * pair_value:
        raise ValueError("é necessário 0 <= a <= b <= 2a")
    side = (3 * global_value - 2 * pair_value) / 2
    edges = [
        (0, 1, 2 * pair_value),
        (0, 2, side),
        (1, 2, side),
    ]
    problem = weighted_graph_pair_kernel(3, edges)
    density = weighted_exact_density_profile(3, edges)
    expected = [F(0), pair_value, global_value]
    cumulative = [density[0], max(density[:2]), max(density)]
    if cumulative != expected:
        raise ArithmeticError("o perfil de três históricos não fechou")
    return {
        **problem,
        "expected_profile": expected,
        "exact_density_profile": density,
    }


def subset_sum_private_intervention_instance(
    values: Sequence[int], target_sum: int
) -> dict[str, Any]:
    """Redução exata de SUBSET SUM para intervenção privada em estrela."""

    integers = [int(value) for value in values]
    if (
        not integers
        or any(value <= 0 for value in integers)
        or not 0 < target_sum < sum(integers)
    ):
        raise ValueError("instância SUBSET SUM inválida")
    total = sum(integers)
    weights = [F(value, total) for value in integers]
    threshold = F(total - target_sum, 2 * total - target_sum)
    rows = []
    for size in range(len(integers) + 1):
        for subset in combinations(range(len(integers)), size):
            removed = sum(integers[index] for index in subset)
            residual_mass = F(total - removed, total)
            residual_risk = residual_mass / (1 + residual_mass)
            feasible = removed <= target_sum and residual_risk <= threshold
            if feasible != (removed == target_sum):
                raise ArithmeticError("a equivalência com SUBSET SUM falhou")
            rows.append({
                "subset": subset,
                "cost": removed,
                "residual_risk": residual_risk,
                "feasible": feasible,
            })
    return {
        **binary_star_kernel(weights),
        "integer_values": integers,
        "budget": target_sum,
        "threshold": threshold,
        "subsets": rows,
        "has_solution": any(row["feasible"] for row in rows),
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


def local_rank_profile_bound(
    order: int,
    larger_order: int,
    ranked_contributions: Sequence[tuple[int, F]],
) -> F:
    """Cota adaptativa obtida dos postos locais de subgradientes.

    Cada par contém ``(d_v,c_v)`` para uma saída e para uma escolha fixada de
    subgradientes balanceados de um prior ótimo de ordem ``larger_order``.
    """

    if order < 1 or order > larger_order:
        raise ValueError("ordens inválidas")
    bound = F(0)
    for raw_dimension, raw_contribution in ranked_contributions:
        dimension = int(raw_dimension)
        contribution = F(raw_contribution)
        if dimension < 0 or dimension > larger_order - 1 or contribution < 0:
            raise ValueError("posto local ou contribuição inválidos")
        coefficient = (
            F(0)
            if dimension > order - 1
            else F(comb(order - 1, dimension), comb(larger_order - 1, dimension))
        )
        bound += coefficient * contribution
    return bound


def vector_extended_profile_is_admissible(
    values: Sequence[F], action_dimension: int
) -> bool:
    """Caracteriza a realizabilidade ampliada convexa em dimensão ``r``."""

    profile = [F(value) for value in values]
    dimension = int(action_dimension)
    if (
        isinstance(action_dimension, bool)
        or dimension < 1
        or not profile
        or profile[0] != 0
        or any(value < 0 for value in profile)
        or any(left > right for left, right in zip(profile, profile[1:]))
    ):
        return False
    return all(
        profile[order - 1] * comb(order, dimension)
        >= profile[order] * comb(order - 1, dimension)
        for order in range(dimension + 1, len(profile))
    )


def vector_extremal_block_envelope(
    values: Sequence[F], action_dimension: int, order: int
) -> F:
    """Envelope da construção inversa vetorial por blocos disjuntos."""

    profile = [F(value) for value in values]
    dimension = int(action_dimension)
    if not vector_extended_profile_is_admissible(profile, dimension):
        raise ValueError("perfil vetorial ampliado não admissível")
    if order < 1:
        raise ValueError("a ordem deve ser positiva")
    terms: list[F] = []
    for block_order, value in enumerate(profile[1:], 2):
        local_dimension = min(dimension, block_order - 1)
        selected = min(order, block_order) - 1
        numerator = 0 if selected < local_dimension else comb(selected, local_dimension)
        terms.append(F(numerator, comb(block_order - 1, local_dimension)) * value)
    return max(terms, default=F(0))


def minimum_enlarged_action_dimension(values: Sequence[F]) -> int:
    """Menor dimensão convexa para realizabilidade ampliada do perfil."""

    profile = [F(value) for value in values]
    if (
        not profile
        or profile[0] != 0
        or any(value < 0 for value in profile)
        or any(left > right for left, right in zip(profile, profile[1:]))
    ):
        raise ValueError("o perfil deve ser não negativo, monótono e começar em zero")
    for dimension in range(1, max(2, len(profile))):
        if vector_extended_profile_is_admissible(profile, dimension):
            return dimension
    raise ArithmeticError("a dimensão ampliada deveria existir")


def extremal_support_rigidity_certificate(
    order: int,
    larger_order: int,
    action_dimension: int,
    components: Sequence[tuple[int, F]],
) -> dict[str, Any]:
    """Certifica a separação estrita causada por componente de suporte menor."""

    dimension = int(action_dimension)
    if not dimension + 1 <= order < larger_order:
        raise ValueError("é necessário r+1 <= k < m")
    normalized = [(int(size), F(value)) for size, value in components]
    if any(
        size < 1 or size > dimension + 1 or value < 0
        for size, value in normalized
    ):
        raise ValueError("componente inválida")
    total = sum((value for _, value in normalized), F(0))
    ambient = vector_profile_coefficient(order, larger_order, dimension) * total
    refined = sum(
        (
            F(comb(order - 1, size - 1), comb(larger_order - 1, size - 1))
            * value
            for size, value in normalized
        ),
        F(0),
    )
    lower_support_positive = any(
        value > 0 and size < dimension + 1 for size, value in normalized
    )
    if refined < ambient or (lower_support_positive and not refined > ambient):
        raise ArithmeticError("a rigidez binomial falhou")
    return {
        "total_contribution": total,
        "ambient_bound": ambient,
        "refined_bound": refined,
        "strict": refined > ambient,
        "all_positive_components_full_support": not lower_support_positive,
    }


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


def deficiency_profile_certificate(
    kernel: Sequence[Sequence[F]],
    approximate_kernel: Sequence[Sequence[F]],
    postprocessing: Sequence[Sequence[F]],
    targets: Sequence[F],
    scales: Sequence[F] | None = None,
) -> dict[str, Any]:
    """Certifica a cota direcional induzida por um pós-processamento dado."""

    from .perfil import exact_obstruction_profile

    left_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    right_kernel, right_targets, right_scales = normalize_problem(
        approximate_kernel, targets, scales
    )
    composed = apply_postprocessing(left_kernel, postprocessing)
    if (
        rational_targets != right_targets
        or rational_scales != right_scales
        or len(composed[0]) != len(right_kernel[0])
    ):
        raise ValueError("experimentos não alinhados após o pós-processamento")
    row_error = max(
        total_variation(composed[index], right_kernel[index])
        for index in range(len(rational_targets))
    )
    diameter = max(rational_targets) - min(rational_targets)
    bound = diameter / min(rational_scales) * row_error
    left_profile = [
        row["risk"]
        for row in exact_obstruction_profile(
            left_kernel, rational_targets, rational_scales
        )["rows"]
    ]
    right_profile = [
        row["risk"]
        for row in exact_obstruction_profile(
            right_kernel, rational_targets, rational_scales
        )["rows"]
    ]
    directional_differences = [
        left - right for left, right in zip(left_profile, right_profile)
    ]
    if any(value > bound for value in directional_differences):
        raise ArithmeticError("a cota de deficiência foi violada")
    return {
        "composed_kernel": composed,
        "row_error": row_error,
        "diameter": diameter,
        "bound": bound,
        "source_profile": left_profile,
        "target_profile": right_profile,
        "directional_differences": directional_differences,
        "verified": True,
    }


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
