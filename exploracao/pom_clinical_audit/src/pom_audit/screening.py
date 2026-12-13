"""Perfis de limiar, triagem certificada e restrições de intervenção.

As rotinas deste módulo separam três objetos que não devem ser confundidos:

* o risco minimax global de uma representação;
* uma testemunha de limiar, suficiente para descartar uma candidata;
* as contribuições duais por saída, que limitam o efeito de intervenções.

Todo valor usado como certificado é recomposto com ``Fraction``. O solucionador
numérico pode propor ações e priors, mas não decide sozinho se uma igualdade é
exata.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations
from typing import Any, Callable, Mapping, Sequence

from .general_kernel import (
    RationalLike,
    dual_bayes_certificate,
    normalize_problem,
    verify_minimax_certificate,
    verify_solver_result,
)
from .minimax import solve_kernel


ExactSolver = Callable[[list[list[F]], list[F], list[F]], dict[str, Any]]


def _fraction(value: RationalLike) -> F:
    if isinstance(value, bool):
        raise TypeError("booleano não é um limiar racional")
    if isinstance(value, float):
        return F(str(value))
    return F(value)


def _exact_subproblem(
    kernel: list[list[F]],
    targets: list[F],
    scales: list[F],
    subset: tuple[int, ...],
    solver: ExactSolver,
) -> dict[str, Any]:
    sub_kernel = [kernel[index] for index in subset]
    sub_targets = [targets[index] for index in subset]
    sub_scales = [scales[index] for index in subset]
    proposal = solver(sub_kernel, sub_targets, sub_scales)
    certificate = verify_solver_result(
        sub_kernel,
        sub_targets,
        proposal,
        sub_scales,
    )
    if not certificate["optimal"]:
        raise ArithmeticError(f"subproblema {subset} sem certificado exato")
    return {
        "subset": subset,
        "risk": certificate["lower"],
        "decoder": list(proposal["decoder"]),
        "prior": list(proposal["prior"]),
        "certificate": certificate,
    }


def exact_obstruction_profile(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    scales: Sequence[RationalLike] | None = None,
    *,
    max_order: int | None = None,
    solver: ExactSolver = solve_kernel,
    max_histories: int = 12,
) -> dict[str, Any]:
    """Enumera o perfil cumulativo por cardinalidade em instâncias pequenas."""

    rational_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    histories = len(rational_targets)
    if histories > max_histories:
        raise ValueError("perfil exaustivo excede o limite declarado")
    stop = histories if max_order is None else int(max_order)
    if stop < 1 or stop > histories:
        raise ValueError("ordem máxima fora do intervalo permitido")

    rows: list[dict[str, Any]] = []
    cumulative = F(0)
    cumulative_witness: tuple[int, ...] = (0,)
    cumulative_prior: list[F] = [F(1)]
    cumulative_decoder: list[F] = [rational_targets[0]] * len(rational_kernel[0])
    calls = 0
    for order in range(1, stop + 1):
        best: dict[str, Any] | None = None
        for subset in combinations(range(histories), order):
            result = _exact_subproblem(
                rational_kernel,
                rational_targets,
                rational_scales,
                subset,
                solver,
            )
            calls += 1
            if best is None or (result["risk"], tuple(-i for i in subset)) > (
                best["risk"],
                tuple(-i for i in best["subset"]),
            ):
                best = result
        if best is None:
            raise ArithmeticError("ordem sem subfamílias")
        if best["risk"] > cumulative:
            cumulative = best["risk"]
            cumulative_witness = best["subset"]
            cumulative_prior = best["prior"]
            cumulative_decoder = best["decoder"]
        rows.append(
            {
                "order": order,
                "risk": cumulative,
                "witness": cumulative_witness,
                "witness_prior": list(cumulative_prior),
                "witness_decoder": list(cumulative_decoder),
                "exact_order_risk": best["risk"],
                "exact_order_witness": best["subset"],
                "exact_order_prior": list(best["prior"]),
                "exact_order_decoder": list(best["decoder"]),
            }
        )
    global_risk = rows[-1]["risk"] if stop == histories else None
    critical_order = (
        min(row["order"] for row in rows if row["risk"] == global_risk)
        if global_risk is not None
        else None
    )
    return {
        "rows": rows,
        "global_risk": global_risk,
        "critical_order": critical_order,
        "solver_calls": calls,
        "status": "exact",
    }


def threshold_order_from_profile(
    profile: Mapping[str, Any],
    threshold: RationalLike,
) -> int | None:
    """Retorna ``κ_τ``; ``None`` representa infinito."""

    tau = _fraction(threshold)
    if tau <= 0:
        raise ValueError("o limiar deve ser estritamente positivo")
    for row in profile.get("rows", []):
        if _fraction(row["risk"]) >= tau:
            return int(row["order"])
    return None


def threshold_witness(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    threshold: RationalLike,
    scales: Sequence[RationalLike] | None = None,
    *,
    max_order: int | None = None,
    solver: ExactSolver = solve_kernel,
    max_histories: int = 12,
) -> dict[str, Any]:
    """Busca a primeira ordem que certifica risco ao menos ``threshold``.

    A busca termina no primeiro certificado encontrado. Logo, quando retorna
    uma testemunha, sua ordem é mínima relativamente às ordens efetivamente
    enumeradas e a decisão não utiliza o risco global da candidata.
    """

    tau = _fraction(threshold)
    if tau <= 0:
        raise ValueError("o limiar deve ser estritamente positivo")
    rational_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    histories = len(rational_targets)
    if histories > max_histories:
        raise ValueError("busca de testemunha excede o limite declarado")
    stop = histories if max_order is None else int(max_order)
    if stop < 1 or stop > histories:
        raise ValueError("ordem máxima fora do intervalo permitido")
    calls = 0
    for order in range(1, stop + 1):
        for subset in combinations(range(histories), order):
            result = _exact_subproblem(
                rational_kernel,
                rational_targets,
                rational_scales,
                subset,
                solver,
            )
            calls += 1
            if result["risk"] >= tau:
                return {
                    "eliminated": True,
                    "threshold": tau,
                    "threshold_order": order,
                    "witness": subset,
                    "witness_risk": result["risk"],
                    "solver_calls": calls,
                    "certificate": result["certificate"],
                }
    return {
        "eliminated": False,
        "threshold": tau,
        "threshold_order": None,
        "witness": None,
        "witness_risk": None,
        "solver_calls": calls,
        "certificate": None,
    }


def prior_bank_screen(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    priors: Sequence[Sequence[RationalLike]],
    incumbent_upper: RationalLike,
    scales: Sequence[RationalLike] | None = None,
) -> dict[str, Any]:
    """Triagem por um banco fixado de priors duais."""

    if not priors:
        raise ValueError("banco de priors vazio")
    threshold = _fraction(incumbent_upper)
    bounds = [
        dual_bayes_certificate(kernel, targets, prior, scales)["value"]
        for prior in priors
    ]
    best_index = max(range(len(bounds)), key=lambda index: (bounds[index], -index))
    return {
        "eliminated": bounds[best_index] >= threshold,
        "incumbent_upper": threshold,
        "lower_bound": bounds[best_index],
        "prior_index": best_index,
        "bounds": bounds,
    }


def intervention_budget_certificate(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    decoder: Sequence[RationalLike],
    optimal_prior: Sequence[RationalLike],
    touched_outputs: Sequence[int],
    desired_risk: RationalLike,
    scales: Sequence[RationalLike] | None = None,
) -> dict[str, Any]:
    """Condição necessária para uma intervenção restrita a certas saídas."""

    rational_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    verified = verify_minimax_certificate(
        rational_kernel,
        rational_targets,
        decoder,
        optimal_prior,
        rational_scales,
    )
    if not verified["optimal"]:
        raise ValueError("as contribuições exigem um prior global ótimo certificado")
    touched = tuple(sorted(set(int(index) for index in touched_outputs)))
    outputs = len(rational_kernel[0])
    if any(index < 0 or index >= outputs for index in touched):
        raise ValueError("índice de saída fora do alfabeto")
    contributions = verified["dual"]["column_values"]
    selected_mass = sum((contributions[index] for index in touched), F(0))
    target = _fraction(desired_risk)
    required_mass = max(F(0), verified["lower"] - target)
    lower_bound = verified["lower"] - selected_mass
    return {
        "risk": verified["lower"],
        "desired_risk": target,
        "column_contributions": contributions,
        "touched_outputs": touched,
        "selected_contribution": selected_mass,
        "required_contribution": required_mass,
        "necessary_condition_satisfied": selected_mass >= required_mass,
        "post_intervention_lower_bound": lower_bound,
    }


def verify_preserved_output_intervention(
    original_kernel: Sequence[Sequence[RationalLike]],
    modified_kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    decoder: Sequence[RationalLike],
    optimal_prior: Sequence[RationalLike],
    touched_outputs: Sequence[int],
    preserved_output_map: Mapping[int, int],
    scales: Sequence[RationalLike] | None = None,
) -> dict[str, Any]:
    """Verifica a hipótese de preservação e a cota na representação modificada.

    ``preserved_output_map`` associa cada saída antiga não tocada à coluna
    correspondente do novo kernel. Saídas tocadas podem ser removidas,
    divididas ou substituídas por qualquer número de colunas novas.
    """

    old, rational_targets, rational_scales = normalize_problem(
        original_kernel, targets, scales
    )
    new, new_targets, new_scales = normalize_problem(
        modified_kernel, targets, scales
    )
    if new_targets != rational_targets or new_scales != rational_scales:
        raise ArithmeticError("a intervenção alterou alvos ou escalas")
    verified = verify_minimax_certificate(
        old,
        rational_targets,
        decoder,
        optimal_prior,
        rational_scales,
    )
    if not verified["optimal"]:
        raise ValueError("o prior original deve ser globalmente ótimo")
    touched = set(int(index) for index in touched_outputs)
    untouched = set(range(len(old[0]))) - touched
    if set(preserved_output_map) != untouched:
        raise ValueError("o mapa deve cobrir exatamente as saídas não tocadas")
    mapped = list(preserved_output_map.values())
    if len(set(mapped)) != len(mapped) or any(index < 0 or index >= len(new[0]) for index in mapped):
        raise ValueError("mapa de saídas preservadas inválido")
    for old_output, new_output in preserved_output_map.items():
        if any(old[row][old_output] != new[row][new_output] for row in range(len(old))):
            raise ValueError("uma saída declarada preservada foi modificada")
    original_contributions = verified["dual"]["column_values"]
    coarse_lower = sum(
        (original_contributions[index] for index in untouched),
        F(0),
    )
    modified_dual = dual_bayes_certificate(
        new,
        rational_targets,
        optimal_prior,
        rational_scales,
    )
    if modified_dual["value"] < coarse_lower:
        raise ArithmeticError("a cota por saídas preservadas foi violada")
    return {
        "original_risk": verified["lower"],
        "coarse_lower_bound": coarse_lower,
        "modified_dual_lower_bound": modified_dual["value"],
        "bound_verified": True,
        "untouched_outputs": tuple(sorted(untouched)),
    }
