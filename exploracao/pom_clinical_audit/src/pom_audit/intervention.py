"""Seleção certificada de representações sob orçamento finito.

O módulo separa auditoria exaustiva, monotonicidade sob pós-processamento
estocástico e triagem por limites duais. A triagem não é tratada como prova de
qualidade de uma intervenção.
"""

from __future__ import annotations

from fractions import Fraction as F
from typing import Any, Sequence

from .general_kernel import (
    RationalLike,
    dual_bayes_certificate,
    normalize_problem,
    primal_risk,
    rational_summary,
    verify_solver_result,
)
from .minimax import solve_kernel


def _fraction(value: RationalLike) -> F:
    if isinstance(value, bool):
        raise TypeError("valores booleanos não são custos racionais")
    if isinstance(value, float):
        return F(str(value))
    return F(value)


def _stochastic_matrix(
    matrix: Sequence[Sequence[RationalLike]],
    *,
    label: str,
) -> list[list[F]]:
    if not matrix:
        raise ValueError(f"{label} vazio")
    try:
        normalized, _, _ = normalize_problem(matrix, [F(0)] * len(matrix))
    except ValueError as error:
        raise ValueError(f"{label} inválido: {error}") from error
    return normalized


def compose_kernels(
    informative: Sequence[Sequence[RationalLike]],
    garbling: Sequence[Sequence[RationalLike]],
) -> list[list[F]]:
    """Compõe dois kernels linha-estocásticos em aritmética racional."""

    left = _stochastic_matrix(informative, label="kernel informativo")
    right = _stochastic_matrix(garbling, label="pós-processamento")
    if len(left[0]) != len(right):
        raise ValueError("dimensões incompatíveis na composição de kernels")
    return [
        [
            sum(
                (left[row][middle] * right[middle][column] for middle in range(len(right))),
                F(0),
            )
            for column in range(len(right[0]))
        ]
        for row in range(len(left))
    ]


def lift_decoder(
    decoder: Sequence[RationalLike],
    garbling: Sequence[Sequence[RationalLike]],
) -> list[F]:
    """Derandomiza por esperança uma ação definida após o garbling."""

    transition = _stochastic_matrix(garbling, label="pós-processamento")
    coarse_decoder = [_fraction(value) for value in decoder]
    if len(coarse_decoder) != len(transition[0]):
        raise ValueError("decodificador incompatível com o pós-processamento")
    return [
        sum(
            (
                transition[source][output] * coarse_decoder[output]
                for output in range(len(coarse_decoder))
            ),
            F(0),
        )
        for source in range(len(transition))
    ]


def garbling_monotonicity_certificate(
    informative: Sequence[Sequence[RationalLike]],
    coarsened: Sequence[Sequence[RationalLike]],
    garbling: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    scales: Sequence[RationalLike] | None = None,
) -> dict[str, Any]:
    """Certifica a composição e a monotonicidade história a história."""

    fine, rational_targets, rational_scales = normalize_problem(
        informative,
        targets,
        scales,
    )
    coarse, coarse_targets, coarse_scales = normalize_problem(
        coarsened,
        targets,
        scales,
    )
    if coarse_targets != rational_targets or coarse_scales != rational_scales:
        raise ArithmeticError("normalizações incompatíveis")
    transition = _stochastic_matrix(garbling, label="pós-processamento")
    if compose_kernels(fine, transition) != coarse:
        raise ValueError("o kernel declarado não é o pós-processamento informado")

    fine_result = solve_kernel(fine, rational_targets, rational_scales)
    coarse_result = solve_kernel(coarse, rational_targets, rational_scales)
    fine_certificate = verify_solver_result(
        fine,
        rational_targets,
        fine_result,
        rational_scales,
    )
    coarse_certificate = verify_solver_result(
        coarse,
        rational_targets,
        coarse_result,
        rational_scales,
    )
    if not fine_certificate["optimal"] or not coarse_certificate["optimal"]:
        raise ArithmeticError("monotonicidade requer riscos certificados exatamente")

    lifted = lift_decoder(coarse_result["decoder"], transition)
    lifted_risk = primal_risk(fine, rational_targets, lifted, rational_scales)
    coarse_losses = coarse_certificate["primal"]["losses"]
    jensen_by_history = [
        lifted_loss <= coarse_loss
        for lifted_loss, coarse_loss in zip(lifted_risk["losses"], coarse_losses)
    ]
    if not all(jensen_by_history):
        raise ArithmeticError("a desigualdade de Jensen falhou na verificação exata")
    if not (
        fine_certificate["lower"]
        <= lifted_risk["value"]
        <= coarse_certificate["lower"]
    ):
        raise ArithmeticError("cadeia de monotonicidade inconsistente")
    return {
        "composition_exact": True,
        "informative_risk": fine_certificate["lower"],
        "coarsened_risk": coarse_certificate["lower"],
        "improvement": coarse_certificate["lower"] - fine_certificate["lower"],
        "lifted_decoder": lifted,
        "lifted_upper": lifted_risk["value"],
        "jensen_by_history": jensen_by_history,
        "informative_certificate": fine_certificate,
        "coarsened_certificate": coarse_certificate,
    }


def dual_screening_bound(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    prior: Sequence[RationalLike],
    scales: Sequence[RationalLike] | None = None,
) -> F:
    """Limite inferior exato para um candidato usando um prior fixado."""

    return dual_bayes_certificate(kernel, targets, prior, scales)["value"]


def _pareto_identifiers(audits: Sequence[dict[str, Any]]) -> list[str]:
    frontier: list[str] = []
    for candidate in audits:
        dominated = any(
            other["cost"] <= candidate["cost"]
            and other["risk"] <= candidate["risk"]
            and (
                other["cost"] < candidate["cost"]
                or other["risk"] < candidate["risk"]
            )
            for other in audits
        )
        if not dominated:
            frontier.append(candidate["identifier"])
    return sorted(frontier)


def certify_finite_catalog(
    candidates: Sequence[dict[str, Any]],
    targets: Sequence[RationalLike],
    budget: RationalLike,
    scales: Sequence[RationalLike] | None = None,
    *,
    reference_prior: Sequence[RationalLike] | None = None,
) -> dict[str, Any]:
    """Resolve e certifica exaustivamente um catálogo finito."""

    if not candidates:
        raise ValueError("catálogo vazio")
    rational_budget = _fraction(budget)
    if rational_budget < 0:
        raise ValueError("orçamento negativo")
    identifiers = [str(candidate.get("identifier", "")) for candidate in candidates]
    if any(not identifier for identifier in identifiers) or len(set(identifiers)) != len(identifiers):
        raise ValueError("identificadores devem ser não vazios e únicos")

    audits: list[dict[str, Any]] = []
    expected_histories = len(targets)
    for identifier, candidate in zip(identifiers, candidates):
        if "kernel" not in candidate or "cost" not in candidate:
            raise ValueError(f"candidato {identifier} sem kernel ou custo")
        cost = _fraction(candidate["cost"])
        if cost < 0:
            raise ValueError(f"candidato {identifier} com custo negativo")
        kernel, rational_targets, rational_scales = normalize_problem(
            candidate["kernel"],
            targets,
            scales,
        )
        if len(kernel) != expected_histories:
            raise ValueError(f"candidato {identifier} com número de históricos distinto")
        result = solve_kernel(kernel, rational_targets, rational_scales)
        certificate = verify_solver_result(
            kernel,
            rational_targets,
            result,
            rational_scales,
        )
        if not certificate["optimal"]:
            raise ArithmeticError(f"candidato {identifier} não foi certificado exatamente")
        audit = {
            "identifier": identifier,
            "cost": cost,
            "feasible": cost <= rational_budget,
            "risk": certificate["lower"],
            "decoder": list(result["decoder"]),
            "prior": list(result["prior"]),
            "method": result.get("method", "não informado"),
            "certificate": certificate,
        }
        if reference_prior is not None:
            audit["reference_prior_lower_bound"] = dual_screening_bound(
                kernel,
                rational_targets,
                reference_prior,
                rational_scales,
            )
        audits.append(audit)

    feasible = [candidate for candidate in audits if candidate["feasible"]]
    if not feasible:
        raise ValueError("nenhum candidato respeita o orçamento")
    selected = min(
        feasible,
        key=lambda candidate: (
            candidate["risk"],
            candidate["cost"],
            candidate["identifier"],
        ),
    )
    if any(candidate["risk"] < selected["risk"] for candidate in feasible):
        raise ArithmeticError("seleção inconsistente com a enumeração exata")
    return {
        "budget": rational_budget,
        "objective": "minimum_exact_minimax_risk_in_finite_feasible_catalog",
        "selected": selected["identifier"],
        "selected_risk": selected["risk"],
        "selected_cost": selected["cost"],
        "feasible_identifiers": sorted(candidate["identifier"] for candidate in feasible),
        "pareto_identifiers": _pareto_identifiers(audits),
        "audits": audits,
        "catalog_optimality_exact": True,
    }


def serializable_catalog(result: dict[str, Any]) -> dict[str, Any]:
    """Reduz um certificado de catálogo a JSON sem descartar testemunhas."""

    return {
        "budget": str(result["budget"]),
        "objective": result["objective"],
        "selected": result["selected"],
        "selected_risk": str(result["selected_risk"]),
        "selected_cost": str(result["selected_cost"]),
        "feasible_identifiers": result["feasible_identifiers"],
        "pareto_identifiers": result["pareto_identifiers"],
        "catalog_optimality_exact": result["catalog_optimality_exact"],
        "audits": [
            {
                "identifier": audit["identifier"],
                "cost": str(audit["cost"]),
                "feasible": audit["feasible"],
                "risk": str(audit["risk"]),
                "decoder": [str(value) for value in audit["decoder"]],
                "prior": [str(value) for value in audit["prior"]],
                "method": audit["method"],
                "reference_prior_lower_bound": (
                    str(audit["reference_prior_lower_bound"])
                    if "reference_prior_lower_bound" in audit
                    else None
                ),
                "certificate": rational_summary(audit["certificate"]),
            }
            for audit in result["audits"]
        ],
    }
