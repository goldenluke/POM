"""Reconstrução racional pós-solução para o problema minimax finito.

O solucionador congelado continua sendo a fonte da proposta numérica usada no
estudo confirmatório. Este módulo é uma extensão posterior e separada: quando
o par primal--dual proposto tem gap racional positivo, ele tenta reconstruir
conjuntamente o vértice ativo sobre ``Fraction``. Proximidade numérica nunca é
usada como critério de aceitação.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations
from typing import Any, Sequence

from .general_kernel import (
    dual_bayes_certificate,
    normalize_problem,
    verify_minimax_certificate,
)
from .minimax import solve_kernel as solve_kernel_frozen


def _solve_full_rank(rows: list[list[F]], rhs: list[F]) -> list[F] | None:
    if not rows or len(rows) != len(rhs):
        return None
    matrix = [list(row) + [value] for row, value in zip(rows, rhs)]
    row_count = len(matrix)
    columns = len(matrix[0]) - 1
    pivot_row = 0
    pivots: list[int] = []
    for column in range(columns):
        pivot = next(
            (row for row in range(pivot_row, row_count) if matrix[row][column]),
            None,
        )
        if pivot is None:
            continue
        matrix[pivot_row], matrix[pivot] = matrix[pivot], matrix[pivot_row]
        scale = matrix[pivot_row][column]
        matrix[pivot_row] = [value / scale for value in matrix[pivot_row]]
        for row in range(row_count):
            if row == pivot_row or not matrix[row][column]:
                continue
            scale = matrix[row][column]
            matrix[row] = [
                left - scale * right
                for left, right in zip(matrix[row], matrix[pivot_row])
            ]
        pivots.append(column)
        pivot_row += 1
    if any(
        all(matrix[row][column] == 0 for column in range(columns))
        and matrix[row][-1] != 0
        for row in range(pivot_row, row_count)
    ):
        return None
    if len(pivots) != columns:
        return None
    solution = [F(0)] * columns
    for row, column in enumerate(pivots):
        solution[column] = matrix[row][-1]
    return solution


def _snap_to_targets(decoder: Sequence[F], targets: Sequence[F]) -> list[F]:
    """Usa proximidade somente para propor a célula linear a verificar."""

    scale = max(F(1), max(targets) - min(targets))
    proposal_tolerance = scale / 10**10
    snapped: list[F] = []
    for value in decoder:
        nearest = min(targets, key=lambda target: (abs(value - target), target))
        snapped.append(nearest if abs(value - nearest) <= proposal_tolerance else value)
    return snapped


def _result_from_certificate(
    certificate: dict[str, Any],
    method: str,
    *,
    source_method: str,
) -> dict[str, Any]:
    return {
        "lower": certificate["lower"],
        "upper": certificate["upper"],
        "gap": certificate["gap"],
        "decoder": certificate["primal"]["decoder"],
        "prior": certificate["dual"]["prior"],
        "signed": certificate["dual"]["signed"],
        "optimal": certificate["optimal"],
        "method": method,
        "source_method": source_method,
    }


def repair_exact_minimax_vertex(
    kernel: Sequence[Sequence[Any]],
    targets: Sequence[Any],
    scales: Sequence[Any] | None,
    proposal: dict[str, Any],
) -> dict[str, Any] | None:
    """Reconstrói exatamente o vértice primal--dual indicado pela proposta."""

    rational_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    raw_decoder = [F(value) for value in proposal.get("decoder", [])]
    if len(raw_decoder) != len(rational_kernel[0]):
        return None
    candidate = _snap_to_targets(raw_decoder, rational_targets)
    target_values = set(rational_targets)
    free = [
        output
        for output, value in enumerate(candidate)
        if value not in target_values
    ]
    active_size = len(free) + 1
    if not free or active_size > len(rational_targets):
        return None
    free_position = {state: column for column, state in enumerate(free)}

    def affine_risk(index: int) -> tuple[F, list[F]]:
        constant = F(0)
        coefficients = [F(0)] * len(free)
        for state, probability in enumerate(rational_kernel[index]):
            weight = probability / rational_scales[index]
            if state in free_position:
                sign = F(1) if candidate[state] >= rational_targets[index] else F(-1)
                coefficients[free_position[state]] += weight * sign
                constant -= weight * sign * rational_targets[index]
            else:
                constant += weight * abs(candidate[state] - rational_targets[index])
        return constant, coefficients

    affine = [affine_risk(index) for index in range(len(rational_targets))]
    numerical_support = tuple(
        index
        for index, mass in enumerate(proposal.get("prior", []))
        if F(mass) > 0
    )

    def active_candidates():
        if len(numerical_support) == active_size:
            yield numerical_support
        for active in combinations(range(len(rational_targets)), active_size):
            if active != numerical_support:
                yield active

    for active in active_candidates():
        primal_rows = [affine[index][1] + [F(-1)] for index in active]
        primal_rhs = [-affine[index][0] for index in active]
        primal_solution = _solve_full_rank(primal_rows, primal_rhs)
        if primal_solution is None:
            continue
        repaired = candidate[:]
        for column, state in enumerate(free):
            repaired[state] = primal_solution[column]
        radius = primal_solution[-1]
        low, high = min(rational_targets), max(rational_targets)
        if radius < 0 or any(value < low or value > high for value in repaired):
            continue
        if any(
            (candidate[state] >= rational_targets[index] > repaired[state])
            or (candidate[state] < rational_targets[index] < repaired[state])
            or repaired[state] == rational_targets[index]
            for state in free
            for index in range(len(rational_targets))
        ):
            continue
        losses = [
            sum(
                (
                    rational_kernel[index][output]
                    * abs(repaired[output] - rational_targets[index])
                    for output in range(len(repaired))
                ),
                F(0),
            )
            / rational_scales[index]
            for index in range(len(rational_targets))
        ]
        if max(losses) != radius or any(losses[index] != radius for index in active):
            continue

        dual_rows = [[F(1)] * active_size]
        dual_rhs = [F(1)]
        for state in free:
            dual_rows.append(
                [
                    rational_kernel[index][state]
                    / rational_scales[index]
                    * (
                        F(1)
                        if repaired[state] > rational_targets[index]
                        else F(-1)
                    )
                    for index in active
                ]
            )
            dual_rhs.append(F(0))
        local_prior = _solve_full_rank(dual_rows, dual_rhs)
        if local_prior is None or any(mass < 0 for mass in local_prior):
            continue
        prior = [F(0)] * len(rational_targets)
        for index, mass in zip(active, local_prior):
            prior[index] = mass
        exact_dual = dual_bayes_certificate(
            rational_kernel, rational_targets, prior, rational_scales
        )
        if exact_dual["value"] != radius:
            continue
        certificate = verify_minimax_certificate(
            rational_kernel,
            rational_targets,
            repaired,
            prior,
            rational_scales,
        )
        if certificate["optimal"]:
            return _result_from_certificate(
                certificate,
                "active_exact_primal_dual_vertex",
                source_method=str(proposal.get("method", "unknown")),
            )
    return None


def solve_kernel_exact(
    kernel: Sequence[Sequence[Any]],
    targets: Sequence[Any],
    scales: Sequence[Any] | None = None,
    *,
    require_exact: bool = False,
) -> dict[str, Any]:
    """Resolve, verifica e tenta reparar exatamente uma instância racional.

    Se a reconstrução não fechar, o resultado preserva cotas verificadas e um
    gap positivo. ``require_exact=True`` transforma essa situação em erro
    somente depois que as testemunhas e o diagnóstico foram recomputados.
    """

    rational_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    proposal = solve_kernel_frozen(
        rational_kernel, rational_targets, rational_scales
    )
    certificate = verify_minimax_certificate(
        rational_kernel,
        rational_targets,
        proposal["decoder"],
        proposal["prior"],
        rational_scales,
    )
    source_method = str(proposal.get("method", "verified_bounds"))
    if certificate["optimal"]:
        return _result_from_certificate(
            certificate,
            source_method,
            source_method=source_method,
        )
    repaired = repair_exact_minimax_vertex(
        rational_kernel,
        rational_targets,
        rational_scales,
        proposal,
    )
    if repaired is not None:
        return repaired
    result = _result_from_certificate(
        certificate,
        "verified_positive_gap",
        source_method=source_method,
    )
    if require_exact:
        raise ArithmeticError(
            "reconstrução racional não fechou; "
            f"gap verificado {certificate['gap']}"
        )
    return result
