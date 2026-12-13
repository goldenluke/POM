"""Extensões construtivas dos perfis minimax finitos."""

from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations
from typing import Any, Sequence

from .kernel_finito import (
    RationalLike,
    dual_bayes_certificate,
    normalize_problem,
    verify_solver_result,
)
from .minimax import solve_kernel
from .resultados_estruturais import ambiguous_output_count


def _fraction(value: RationalLike) -> F:
    if isinstance(value, bool):
        raise TypeError("booleano não é coeficiente racional")
    if isinstance(value, float):
        return F(str(value))
    return F(value)


def _prior(prior: Sequence[RationalLike], histories: int) -> list[F]:
    masses = [_fraction(value) for value in prior]
    if (
        len(masses) != histories
        or any(value < 0 for value in masses)
        or sum(masses, F(0)) != 1
    ):
        raise ValueError("prior inválido")
    return masses


def compress_prior(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    prior: Sequence[RationalLike],
    order: int,
    scales: Sequence[RationalLike] | None = None,
) -> dict[str, Any]:
    """Comprime um prior por remoções gulosas com garantia escalar exata.

    Em cada etapa, todas as remoções do suporte corrente são avaliadas por
    medianas ponderadas exatas. A remoção de maior valor é escolhida, com
    desempate pelo menor índice removido.
    """

    rational_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    current = _prior(prior, len(rational_targets))
    initial_support = tuple(index for index, mass in enumerate(current) if mass > 0)
    initial_size = len(initial_support)
    if isinstance(order, bool) or order < 2 or order > initial_size:
        raise ValueError("a ordem deve satisfazer 2 <= k <= |supp(lambda)|")
    initial_certificate = dual_bayes_certificate(
        rational_kernel, rational_targets, current, rational_scales
    )
    initial_value = initial_certificate["value"]
    trace: list[dict[str, Any]] = []
    evaluations = 0
    while True:
        support = tuple(index for index, mass in enumerate(current) if mass > 0)
        support_size = len(support)
        if support_size <= order:
            break
        current_value = dual_bayes_certificate(
            rational_kernel, rational_targets, current, rational_scales
        )["value"]
        candidates: list[tuple[F, int, list[F]]] = []
        for removed in support:
            retained_mass = 1 - current[removed]
            if retained_mass <= 0:
                raise ArithmeticError("remoção degenerada em suporte não unitário")
            candidate = [
                F(0) if index == removed else mass / retained_mass
                for index, mass in enumerate(current)
            ]
            value = dual_bayes_certificate(
                rational_kernel,
                rational_targets,
                candidate,
                rational_scales,
            )["value"]
            candidates.append((value, removed, candidate))
            evaluations += 1
        value, removed, selected = max(
            candidates,
            key=lambda item: (item[0], -item[1]),
        )
        step_factor = F(support_size - 2, support_size - 1)
        guaranteed = step_factor * current_value
        if value < guaranteed:
            raise ArithmeticError("a etapa de compressão violou a garantia universal")
        trace.append(
            {
                "support_size_before": support_size,
                "removed": removed,
                "value_before": current_value,
                "value_after": value,
                "step_factor": step_factor,
                "guaranteed_after": guaranteed,
            }
        )
        current = selected
    final_certificate = dual_bayes_certificate(
        rational_kernel, rational_targets, current, rational_scales
    )
    global_factor = F(order - 1, initial_size - 1)
    global_guarantee = global_factor * initial_value
    if final_certificate["value"] < global_guarantee:
        raise ArithmeticError("a compressão violou a garantia telescópica")
    return {
        "prior": current,
        "support": tuple(index for index, mass in enumerate(current) if mass > 0),
        "initial_support": initial_support,
        "initial_value": initial_value,
        "value": final_certificate["value"],
        "factor": global_factor,
        "guaranteed_value": global_guarantee,
        "evaluations": evaluations,
        "trace": trace,
        "certificate": final_certificate,
    }


def proportional_column_compression(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    scales: Sequence[RationalLike] | None = None,
) -> dict[str, Any]:
    """Funde classes de colunas positivamente proporcionais.

    Colunas nulas são descartadas. Para cada classe não nula, a função também
    fornece o canal de divisão que reconstrói exatamente o kernel original.
    """

    rational_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    histories = len(rational_kernel)
    outputs = len(rational_kernel[0])
    groups: dict[tuple[F, ...], list[int]] = {}
    zero_columns: list[int] = []
    for output in range(outputs):
        column = tuple(rational_kernel[index][output] for index in range(histories))
        pivot = next((value for value in column if value > 0), None)
        if pivot is None:
            zero_columns.append(output)
            continue
        signature = tuple(value / pivot for value in column)
        groups.setdefault(signature, []).append(output)
    classes = tuple(tuple(indices) for _, indices in sorted(groups.items()))
    compressed = [
        [
            sum((rational_kernel[index][output] for output in indices), F(0))
            for indices in classes
        ]
        for index in range(histories)
    ]
    if not classes:
        raise ValueError("kernel sem colunas não nulas")
    normalize_problem(compressed, rational_targets, rational_scales)
    split_probabilities: list[tuple[F, ...]] = []
    for class_index, indices in enumerate(classes):
        pivot_history = next(
            index
            for index in range(histories)
            if compressed[index][class_index] > 0
        )
        probabilities = tuple(
            rational_kernel[pivot_history][output]
            / compressed[pivot_history][class_index]
            for output in indices
        )
        if sum(probabilities, F(0)) != 1:
            raise ArithmeticError("canal de divisão não estocástico")
        for history in range(histories):
            for output, probability in zip(indices, probabilities):
                if (
                    compressed[history][class_index] * probability
                    != rational_kernel[history][output]
                ):
                    raise ArithmeticError("a divisão não reconstrói o kernel")
        split_probabilities.append(probabilities)
    return {
        "kernel": compressed,
        "targets": rational_targets,
        "scales": rational_scales,
        "classes": classes,
        "zero_columns": tuple(zero_columns),
        "split_probabilities": tuple(split_probabilities),
        "original_outputs": outputs,
        "compressed_outputs": len(classes),
    }


def effective_ambiguous_output_count(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
) -> int:
    """Número de classes ambíguas após compressão proporcional exata."""

    compressed = proportional_column_compression(kernel, targets)
    return ambiguous_output_count(compressed["kernel"], compressed["targets"])


def scalar_profile_coefficient(order: int, larger_order: int) -> F:
    if order < 2 or order > larger_order:
        raise ValueError("parâmetros fora do domínio 2 <= k <= m")
    return F(order - 1, larger_order - 1)


def separable_profile_coefficient(order: int, larger_order: int) -> F:
    """Constante escalar para perdas vetoriais separáveis por coordenada."""

    return scalar_profile_coefficient(order, larger_order)


def metric_profile_coefficient(order: int, larger_order: int) -> F:
    """Cota universal demonstrada para perdas métricas."""

    return scalar_profile_coefficient(order, larger_order) / 2


def metric_pair_certificate(
    weights: Sequence[RationalLike],
    distances: Sequence[Sequence[RationalLike]],
) -> dict[str, Any]:
    """Certifica o sanduíche pareado usado na cota para perdas métricas."""

    masses = [_fraction(value) for value in weights]
    size = len(masses)
    matrix = [[_fraction(value) for value in row] for row in distances]
    if (
        not masses
        or any(value < 0 for value in masses)
        or sum(masses, F(0)) <= 0
        or len(matrix) != size
        or any(len(row) != size for row in matrix)
    ):
        raise ValueError("pesos ou matriz de distâncias inválidos")
    for left in range(size):
        if matrix[left][left] != 0:
            raise ValueError("a diagonal da métrica deve ser nula")
        for right in range(size):
            if matrix[left][right] < 0 or matrix[left][right] != matrix[right][left]:
                raise ValueError("a matriz deve ser simétrica e não negativa")
            for middle in range(size):
                if matrix[left][right] > matrix[left][middle] + matrix[middle][right]:
                    raise ValueError("desigualdade triangular violada")
    total_mass = sum(masses, F(0))
    pair_flows = {
        (left, right): masses[left] * masses[right] / total_mass
        for left, right in combinations(range(size), 2)
    }
    pair_value = sum(
        (
            flow * matrix[left][right]
            for (left, right), flow in pair_flows.items()
        ),
        F(0),
    )
    capacities = [
        sum(
            (
                flow
                for pair, flow in pair_flows.items()
                if index in pair
            ),
            F(0),
        )
        for index in range(size)
    ]
    if any(capacity > mass for capacity, mass in zip(capacities, masses)):
        raise ArithmeticError("fluxo pareado excedeu uma capacidade")
    target_losses = [
        sum(
            (masses[index] * matrix[index][action] for index in range(size)),
            F(0),
        )
        for action in range(size)
    ]
    randomized_target_loss = sum(
        (
            masses[action] / total_mass * target_losses[action]
            for action in range(size)
        ),
        F(0),
    )
    if randomized_target_loss != 2 * pair_value:
        raise ArithmeticError("identidade da ação-alvo aleatória falhou")
    return {
        "pair_flows": pair_flows,
        "pair_value": pair_value,
        "capacities": capacities,
        "target_losses": target_losses,
        "randomized_target_loss": randomized_target_loss,
        "half_randomized_target_loss": randomized_target_loss / 2,
    }


def private_intervention_kernel(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    touched_outputs: Sequence[int],
    scales: Sequence[RationalLike] | None = None,
) -> dict[str, Any]:
    """Substitui cada saída tocada por uma cópia privada para cada histórico."""

    rational_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    outputs = len(rational_kernel[0])
    touched = tuple(sorted(set(int(output) for output in touched_outputs)))
    if any(output < 0 or output >= outputs for output in touched):
        raise ValueError("saída tocada fora do alfabeto")
    touched_set = set(touched)
    retained = tuple(output for output in range(outputs) if output not in touched_set)
    transformed: list[list[F]] = []
    for history, row in enumerate(rational_kernel):
        new_row = [row[output] for output in retained]
        for output in touched:
            new_row.extend(
                row[output] if owner == history else F(0)
                for owner in range(len(rational_kernel))
            )
        transformed.append(new_row)
    normalize_problem(transformed, rational_targets, rational_scales)
    return {
        "kernel": transformed,
        "targets": rational_targets,
        "scales": rational_scales,
        "touched_outputs": touched,
        "retained_outputs": retained,
    }


def private_intervention_risk(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    touched_outputs: Sequence[int],
    scales: Sequence[RationalLike] | None = None,
) -> dict[str, Any]:
    """Resolve e certifica o risco após uma intervenção privada ideal."""

    problem = private_intervention_kernel(
        kernel, targets, touched_outputs, scales
    )
    proposal = solve_kernel(problem["kernel"], problem["targets"], problem["scales"])
    certificate = verify_solver_result(
        problem["kernel"],
        problem["targets"],
        proposal,
        problem["scales"],
    )
    if not certificate["optimal"]:
        raise ArithmeticError("risco residual sem certificado exato")
    return {
        **problem,
        "risk": certificate["lower"],
        "decoder": proposal["decoder"],
        "prior": proposal["prior"],
        "certificate": certificate,
    }


def intervention_complementarity_example() -> dict[str, Any]:
    """Contraexemplo exato à submodularidade do benefício de intervenção."""

    kernel = [
        [F(1), F(0)],
        [F(1), F(0)],
        [F(0), F(1)],
        [F(0), F(1)],
    ]
    targets = [F(0), F(1), F(0), F(1)]
    risks = {
        subset: private_intervention_risk(kernel, targets, subset)["risk"]
        for cardinality in range(3)
        for subset in combinations(range(2), cardinality)
    }
    baseline = risks[()]
    benefits = {subset: baseline - risk for subset, risk in risks.items()}
    submodular = (
        benefits[(0,)] + benefits[(1,)]
        >= benefits[(0, 1)] + benefits[()]
    )
    if submodular:
        raise ArithmeticError("o contraexemplo não violou submodularidade")
    return {
        "kernel": kernel,
        "targets": targets,
        "risks": risks,
        "benefits": benefits,
        "submodular": False,
    }


def optimize_private_intervention_by_cuts(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    costs: Sequence[RationalLike],
    threshold: RationalLike,
    scales: Sequence[RationalLike] | None = None,
    *,
    max_outputs: int = 20,
) -> dict[str, Any]:
    """Otimiza exatamente intervenções privadas por geração finita de cortes.

    O problema mestre é resolvido por enumeração exata. Essa escolha mantém o
    certificado independente de tolerâncias de uma MILP e é adequada a
    alfabetos pequenos.
    """

    rational_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    outputs = len(rational_kernel[0])
    if outputs > max_outputs:
        raise ValueError("alfabeto excede o limite exato declarado")
    rational_costs = [_fraction(value) for value in costs]
    tau = _fraction(threshold)
    if len(rational_costs) != outputs or any(value < 0 for value in rational_costs):
        raise ValueError("custos incompatíveis ou negativos")
    if tau < 0:
        raise ValueError("limiar negativo")
    cuts: list[dict[str, Any]] = []
    evaluated: list[dict[str, Any]] = []

    def master_solution() -> tuple[int, ...]:
        feasible: list[tuple[F, int, tuple[int, ...]]] = []
        for mask in range(1 << outputs):
            selected = tuple(output for output in range(outputs) if mask & (1 << output))
            if all(
                sum((cut["contributions"][output] for output in selected), F(0))
                >= cut["rhs"]
                for cut in cuts
            ):
                cost = sum((rational_costs[output] for output in selected), F(0))
                feasible.append((cost, len(selected), selected))
        if not feasible:
            raise ArithmeticError("problema mestre inviável")
        return min(feasible)[2]

    for iteration in range((1 << outputs) + 1):
        selected = master_solution()
        residual = private_intervention_risk(
            rational_kernel,
            rational_targets,
            selected,
            rational_scales,
        )
        cost = sum((rational_costs[output] for output in selected), F(0))
        evaluated.append(
            {
                "iteration": iteration,
                "selected": selected,
                "cost": cost,
                "risk": residual["risk"],
            }
        )
        if residual["risk"] <= tau:
            return {
                "selected_outputs": selected,
                "cost": cost,
                "risk": residual["risk"],
                "threshold": tau,
                "iterations": iteration + 1,
                "cuts": cuts,
                "evaluated": evaluated,
                "residual_certificate": residual["certificate"],
                "optimal": True,
            }
        prior = residual["prior"]
        original_dual = dual_bayes_certificate(
            rational_kernel,
            rational_targets,
            prior,
            rational_scales,
        )
        contributions = list(original_dual["column_values"])
        retained_value = sum(
            (
                contributions[output]
                for output in range(outputs)
                if output not in selected
            ),
            F(0),
        )
        if retained_value != residual["risk"]:
            raise ArithmeticError("decomposição residual por colunas inconsistente")
        rhs = original_dual["value"] - tau
        selected_mass = sum((contributions[output] for output in selected), F(0))
        if selected_mass >= rhs:
            raise ArithmeticError("o corte não exclui a intervenção violadora")
        cuts.append(
            {
                "prior": list(prior),
                "bayes_value": original_dual["value"],
                "contributions": contributions,
                "rhs": rhs,
                "violating_selection": selected,
            }
        )
    raise ArithmeticError("geração de cortes excedeu o limite finito")

