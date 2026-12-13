"""Solucionador autocontido para o problema minimax racional finito.

O HiGHS fornece propostas numéricas. Todos os limites publicados são
recomputados com Fraction; uma proposta só recebe gap zero quando as
testemunhas racionalizadas fecham exatamente a desigualdade primal--dual.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations
from typing import Any, Sequence


def _fraction(value: Any) -> F:
    if isinstance(value, bool):
        raise TypeError("booleano não é coeficiente racional")
    if isinstance(value, float):
        return F(str(value))
    return F(value)


def _data(
    kernel: Sequence[Sequence[Any]],
    targets: Sequence[Any],
    scales: Sequence[Any] | None,
) -> tuple[list[list[F]], list[F], list[F]]:
    rational_kernel = [[_fraction(value) for value in row] for row in kernel]
    rational_targets = [_fraction(value) for value in targets]
    histories = len(rational_targets)
    outputs = len(rational_kernel[0]) if rational_kernel else 0
    rational_scales = (
        [F(1)] * histories
        if scales is None
        else [_fraction(value) for value in scales]
    )
    if (
        not histories
        or not outputs
        or len(rational_kernel) != histories
        or len(rational_scales) != histories
        or min(rational_scales) <= 0
        or any(
            len(row) != outputs
            or min(row) < 0
            or sum(row, F(0)) != 1
            for row in rational_kernel
        )
    ):
        raise ValueError("kernel ou escalas inválidos")
    return rational_kernel, rational_targets, rational_scales


def _verify(
    kernel: list[list[F]],
    targets: list[F],
    scales: list[F],
    decoder: Sequence[Any],
    prior: Sequence[Any],
    signed: Sequence[Sequence[Any]],
) -> dict[str, Any]:
    histories = len(targets)
    outputs = len(kernel[0])
    low, high = min(targets), max(targets)
    rational_decoder = [_fraction(value) for value in decoder]
    rational_prior = [_fraction(value) for value in prior]
    rational_signed = [[_fraction(value) for value in row] for row in signed]
    if (
        len(rational_decoder) != outputs
        or len(rational_prior) != histories
        or len(rational_signed) != histories
        or any(len(row) != outputs for row in rational_signed)
    ):
        raise ValueError("forma inválida do certificado")
    if any(not low <= value <= high for value in rational_decoder):
        raise ValueError("decodificador fora do intervalo dos alvos")
    if min(rational_prior) < 0 or sum(rational_prior, F(0)) != 1:
        raise ValueError("prior inválido")
    if any(
        abs(rational_signed[index][output])
        > rational_prior[index] * kernel[index][output] / scales[index]
        for index in range(histories)
        for output in range(outputs)
    ):
        raise ValueError("capacidade dual inválida")
    residual = [
        -sum((rational_signed[index][output] for index in range(histories)), F(0))
        for output in range(outputs)
    ]
    lower = sum(
        (
            targets[index] * rational_signed[index][output]
            for index in range(histories)
            for output in range(outputs)
        ),
        F(0),
    )
    lower = max(
        F(0),
        lower + sum((min(value * low, value * high) for value in residual), F(0)),
    )
    losses = [
        sum(
            (
                kernel[index][output]
                * abs(rational_decoder[output] - targets[index])
                for output in range(outputs)
            ),
            F(0),
        )
        / scales[index]
        for index in range(histories)
    ]
    upper = max(losses)
    if lower > upper:
        raise ArithmeticError("limite dual excede limite primal")
    return {
        "lower": lower,
        "upper": upper,
        "gap": upper - lower,
        "dual_feasible": not any(residual),
        "residual": residual,
    }


def _certificate(
    kernel: list[list[F]],
    targets: list[F],
    scales: list[F],
    decoder: list[F],
    prior: list[F],
    signed: list[list[F]],
    method: str,
) -> dict[str, Any]:
    verified = _verify(kernel, targets, scales, decoder, prior, signed)
    return {
        **verified,
        "decoder": decoder,
        "prior": prior,
        "signed": signed,
        "flow": [],
        "method": method,
        "optimal": verified["gap"] == 0,
    }


def _solve_full_rank(rows: list[list[F]], rhs: list[F]) -> list[F] | None:
    if not rows:
        return [] if not rhs else None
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
    for row in range(pivot_row, row_count):
        if all(matrix[row][column] == 0 for column in range(columns)) and matrix[row][-1] != 0:
            return None
    if len(pivots) != columns:
        return None
    solution = [F(0)] * columns
    for row, column in enumerate(pivots):
        solution[column] = matrix[row][-1]
    return solution


def _active_exact_decoder(
    kernel: list[list[F]],
    targets: list[F],
    scales: list[F],
    result: dict[str, Any],
) -> list[F] | None:
    candidate = list(result.get("decoder", []))
    lower = result.get("lower")
    if not candidate or lower is None:
        return None
    target_values = set(targets)
    free = [
        output
        for output, value in enumerate(candidate)
        if value not in target_values
    ]
    if not free:
        losses = [
            sum(
                (
                    kernel[index][output] * abs(candidate[output] - targets[index])
                    for output in range(len(candidate))
                ),
                F(0),
            )
            / scales[index]
            for index in range(len(targets))
        ]
        return candidate if max(losses, default=F(0)) == lower else None
    if len(free) > len(targets):
        return None
    free_position = {state: column for column, state in enumerate(free)}

    def affine_risk(index: int) -> tuple[F, list[F]]:
        constant = F(0)
        coefficients = [F(0)] * len(free)
        for state, probability in enumerate(kernel[index]):
            weight = probability / scales[index]
            if state in free_position:
                column = free_position[state]
                sign = 1 if candidate[state] >= targets[index] else -1
                coefficients[column] += weight * sign
                constant -= weight * sign * targets[index]
            else:
                constant += weight * abs(candidate[state] - targets[index])
        return constant, coefficients

    affine = [affine_risk(index) for index in range(len(targets))]
    for active in combinations(range(len(targets)), len(free)):
        rows = [affine[index][1] for index in active]
        rhs = [lower - affine[index][0] for index in active]
        solution = _solve_full_rank(rows, rhs)
        if solution is None:
            continue
        repaired = candidate[:]
        for column, state in enumerate(free):
            repaired[state] = solution[column]
        low, high = min(targets), max(targets)
        if any(value < low or value > high for value in repaired):
            continue
        losses = [
            sum(
                (
                    kernel[index][output] * abs(repaired[output] - targets[index])
                    for output in range(len(repaired))
                ),
                F(0),
            )
            / scales[index]
            for index in range(len(targets))
        ]
        if max(losses, default=F(0)) == lower:
            return repaired
    return None


def _snap_decoder_to_targets(
    decoder: Sequence[F],
    targets: Sequence[F],
) -> list[F]:
    """Produz uma proposta com vértices numéricos próximos de alvos exatos.

    A operação não certifica tolerância: ela apenas oferece um ponto inicial
    para :func:`_active_exact_decoder`. O resultado continua sendo aceito
    somente quando a verificação racional primal--dual retorna gap exatamente
    nulo.
    """

    scale = max(F(1), max(targets) - min(targets))
    proposal_tolerance = scale / 10**10
    snapped: list[F] = []
    for value in decoder:
        nearest = min(targets, key=lambda target: (abs(value - target), target))
        snapped.append(nearest if abs(value - nearest) <= proposal_tolerance else value)
    return snapped


def _active_exact_primal_dual_vertex(
    kernel: list[list[F]],
    targets: list[F],
    scales: list[F],
    result: dict[str, Any],
    dual_bayes_certificate: Any,
) -> dict[str, Any] | None:
    """Reconstrói conjuntamente um vértice primal--dual racional.

    A solução de ponto flutuante serve apenas para identificar uma célula da
    perda absoluta e ordenar os suportes candidatos. Para cada suporte de
    tamanho compatível, as equações dos riscos ativos e as equações de
    equilíbrio dos subgradientes são resolvidas sobre ``Fraction``. O vértice
    só é aceito depois da verificação racional completa em :func:`_certificate`.
    """

    raw_decoder = [_fraction(value) for value in result.get("decoder", [])]
    if len(raw_decoder) != len(kernel[0]):
        return None
    candidate = _snap_decoder_to_targets(raw_decoder, targets)
    target_values = set(targets)
    free = [
        output
        for output, value in enumerate(candidate)
        if value not in target_values
    ]
    active_size = len(free) + 1
    if not free or active_size > len(targets):
        return None
    free_position = {state: column for column, state in enumerate(free)}

    def affine_risk(index: int) -> tuple[F, list[F]]:
        constant = F(0)
        coefficients = [F(0)] * len(free)
        for state, probability in enumerate(kernel[index]):
            weight = probability / scales[index]
            if state in free_position:
                sign = F(1) if candidate[state] >= targets[index] else F(-1)
                coefficients[free_position[state]] += weight * sign
                constant -= weight * sign * targets[index]
            else:
                constant += weight * abs(candidate[state] - targets[index])
        return constant, coefficients

    affine = [affine_risk(index) for index in range(len(targets))]
    numerical_support = tuple(
        index
        for index, mass in enumerate(result.get("prior", []))
        if _fraction(mass) > 0
    )

    def active_candidates():
        if len(numerical_support) == active_size:
            yield numerical_support
        for active in combinations(range(len(targets)), active_size):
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
        low, high = min(targets), max(targets)
        if radius < 0 or any(value < low or value > high for value in repaired):
            continue
        if any(
            (candidate[state] >= targets[index] > repaired[state])
            or (candidate[state] < targets[index] < repaired[state])
            or repaired[state] == targets[index]
            for state in free
            for index in range(len(targets))
        ):
            continue
        losses = [
            sum(
                (
                    kernel[index][output]
                    * abs(repaired[output] - targets[index])
                    for output in range(len(repaired))
                ),
                F(0),
            )
            / scales[index]
            for index in range(len(targets))
        ]
        if max(losses) != radius or any(losses[index] != radius for index in active):
            continue

        dual_rows = [[F(1)] * active_size]
        dual_rhs = [F(1)]
        for state in free:
            dual_rows.append(
                [
                    kernel[index][state]
                    / scales[index]
                    * (F(1) if repaired[state] > targets[index] else F(-1))
                    for index in active
                ]
            )
            dual_rhs.append(F(0))
        local_prior = _solve_full_rank(dual_rows, dual_rhs)
        if local_prior is None or any(mass < 0 for mass in local_prior):
            continue
        prior = [F(0)] * len(targets)
        for index, mass in zip(active, local_prior):
            prior[index] = mass
        exact_dual = dual_bayes_certificate(kernel, targets, prior, scales)
        if exact_dual["value"] != radius:
            continue
        certificate = _certificate(
            kernel,
            targets,
            scales,
            repaired,
            prior,
            exact_dual["signed"],
            "active_exact_primal_dual_vertex",
        )
        if certificate["optimal"]:
            return certificate
    return None


def pair_recovery(
    kernel: Sequence[Sequence[Any]],
    targets: Sequence[Any],
    scales: Sequence[Any] | None = None,
) -> dict[str, Any]:
    """Soluciona exatamente uma família de dois históricos."""

    rational_kernel, rational_targets, rational_scales = _data(
        kernel,
        targets,
        scales,
    )
    if len(rational_targets) != 2:
        raise ValueError("dois históricos são necessários")
    if rational_targets[0] > rational_targets[1]:
        reversed_result = pair_recovery(
            rational_kernel[::-1],
            rational_targets[::-1],
            rational_scales[::-1],
        )
        return _certificate(
            rational_kernel,
            rational_targets,
            rational_scales,
            reversed_result["decoder"],
            reversed_result["prior"][::-1],
            reversed_result["signed"][::-1],
            "exact_pair",
        )
    left = [
        value / rational_scales[0] for value in rational_kernel[0]
    ]
    right = [
        value / rational_scales[1] for value in rational_kernel[1]
    ]
    diameter = rational_targets[1] - rational_targets[0]
    breakpoints = sorted(
        (b / (a + b), output)
        for output, (a, b) in enumerate(zip(left, right))
        if a and b
    )
    slope = sum((left[output] for _, output in breakpoints), F(0))
    probability = F(1, 2)
    position = 0
    while position < len(breakpoints):
        probability = breakpoints[position][0]
        end = position
        while end < len(breakpoints) and breakpoints[end][0] == probability:
            output = breakpoints[end][1]
            slope -= left[output] + right[output]
            end += 1
        if slope <= 0:
            break
        position = end
    capacities = [
        min(probability * a, (1 - probability) * b)
        for a, b in zip(left, right)
    ]
    normalized_decoder: list[F] = []
    ties: list[int] = []
    for output, (a, b) in enumerate(zip(left, right)):
        if probability * a < (1 - probability) * b:
            normalized_decoder.append(F(1))
        else:
            normalized_decoder.append(F(0))
            if probability * a == (1 - probability) * b and a + b:
                ties.append(output)
    difference = sum(
        (
            a * value - b * (1 - value)
            for a, b, value in zip(left, right, normalized_decoder)
        ),
        F(0),
    )
    for output in ties:
        if difference >= 0:
            break
        value = min(F(1), -difference / (left[output] + right[output]))
        normalized_decoder[output] = value
        difference += (left[output] + right[output]) * value
    result = _certificate(
        rational_kernel,
        rational_targets,
        rational_scales,
        [
            rational_targets[0] + diameter * value
            for value in normalized_decoder
        ],
        [probability, 1 - probability],
        [[-value for value in capacities], capacities],
        "exact_pair",
    )
    if not result["optimal"]:
        raise ArithmeticError("construção exata do par falhou")
    return result


def hybrid_recovery(
    kernel: Sequence[Sequence[Any]],
    targets: Sequence[Any],
    scales: Sequence[Any] | None = None,
) -> dict[str, Any]:
    """Produz limites exatos a partir de propostas do HiGHS."""

    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    rational_kernel, rational_targets, rational_scales = _data(
        kernel,
        targets,
        scales,
    )
    histories = len(rational_targets)
    outputs = len(rational_kernel[0])
    low, high = min(rational_targets), max(rational_targets)
    diameter = high - low
    smallest_scale = min(rational_scales)
    if histories == 2:
        return pair_recovery(rational_kernel, rational_targets, rational_scales)

    uniform_prior = [F(1, histories)] * histories
    zero_signed = [[F(0)] * outputs for _ in rational_targets]
    radius = max(
        max(F(0), rational_targets[right] - rational_targets[left])
        / (rational_scales[left] + rational_scales[right])
        for left in range(histories)
        for right in range(histories)
    )
    constant = max(
        rational_targets[index] - radius * rational_scales[index]
        for index in range(histories)
    )
    constant = max(low, min(high, constant))
    best = _certificate(
        rational_kernel,
        rational_targets,
        rational_scales,
        [constant] * outputs,
        uniform_prior,
        zero_signed,
        "constant_fallback",
    )
    if best["optimal"]:
        return best

    for left, right in combinations(range(min(histories, 16)), 2):
        pair = pair_recovery(
            [rational_kernel[left], rational_kernel[right]],
            [rational_targets[left], rational_targets[right]],
            [rational_scales[left], rational_scales[right]],
        )
        if pair["lower"] > best["lower"]:
            prior = [F(0)] * histories
            signed = [row[:] for row in zero_signed]
            prior[left], prior[right] = pair["prior"]
            signed[left], signed[right] = pair["signed"]
            best = _certificate(
                rational_kernel,
                rational_targets,
                rational_scales,
                best["decoder"],
                prior,
                signed,
                "pair_bound",
            )
    if best["optimal"]:
        return best
    if diameter == 0:
        return best

    normalized_targets = [
        (value - low) / diameter for value in rational_targets
    ]
    normalized_weights = [
        [
            value * smallest_scale / scale
            for value in row
        ]
        for row, scale in zip(rational_kernel, rational_scales)
    ]
    distances = histories * outputs
    variable_count = outputs + distances + 1
    rows: list[int] = []
    columns: list[int] = []
    values: list[float] = []
    right_hand: list[float] = []

    def add(entries: list[tuple[int, Any]], bound: Any) -> None:
        row = len(right_hand)
        right_hand.append(float(bound))
        for column, value in entries:
            if value:
                rows.append(row)
                columns.append(column)
                values.append(float(value))

    def sparse_matrix(column_count: int):
        return coo_matrix(
            (values, (rows, columns)),
            shape=(len(right_hand), column_count),
        ).tocsr()

    for index in range(histories):
        for output in range(outputs):
            for sign in (1, -1):
                add(
                    [
                        (output, sign),
                        (outputs + index * outputs + output, -1),
                    ],
                    sign * normalized_targets[index],
                )
        add(
            [
                (
                    outputs + index * outputs + output,
                    normalized_weights[index][output],
                )
                for output in range(outputs)
            ]
            + [(variable_count - 1, -1)],
            0,
        )
    try:
        primal = linprog(
            [0] * (variable_count - 1) + [1],
            A_ub=sparse_matrix(variable_count),
            b_ub=right_hand,
            bounds=[(0, 1)] * outputs + [(0, None)] * (distances + 1),
            method="highs",
        )
        if primal.success:
            decoder = [
                low
                + diameter
                * min(
                    F(1),
                    max(
                        F(0),
                        F(float(value)).limit_denominator(10**12),
                    ),
                )
                for value in primal.x[:outputs]
            ]
            candidate = _certificate(
                rational_kernel,
                rational_targets,
                rational_scales,
                decoder,
                best["prior"],
                best["signed"],
                "sparse_normalized",
            )
            if candidate["upper"] < best["upper"]:
                best = candidate
        if best["optimal"]:
            return best

        rows = []
        columns = []
        values = []
        right_hand = []
        dual_count = histories + distances
        objective = np.zeros(dual_count)
        equality_rows: list[int] = []
        equality_columns: list[int] = []
        equality_values: list[float] = []

        def equality(row: int, column: int, value: Any) -> None:
            equality_rows.append(row)
            equality_columns.append(column)
            equality_values.append(float(value))

        for index in range(histories):
            equality(0, index, 1)
            for output in range(outputs):
                signed_index = histories + index * outputs + output
                objective[signed_index] = -float(normalized_targets[index])
                equality(output + 1, signed_index, -1)
                for sign in (1, -1):
                    add(
                        [
                            (index, -normalized_weights[index][output]),
                            (signed_index, sign),
                        ],
                        0,
                    )
        dual = linprog(
            objective,
            A_ub=sparse_matrix(dual_count),
            b_ub=right_hand,
            A_eq=coo_matrix(
                (
                    equality_values,
                    (equality_rows, equality_columns),
                ),
                shape=(outputs + 1, dual_count),
            ).tocsr(),
            b_eq=[1] + [0] * outputs,
            bounds=[(0, None)] * histories + [(None, None)] * distances,
            method="highs",
        )
        if dual.success:
            rationalize = lambda value: F(float(value)).limit_denominator(10**12)
            prior = [
                max(F(0), rationalize(value))
                for value in dual.x[:histories]
            ]
            total = sum(prior, F(0))
            prior = (
                [value / total for value in prior]
                if total
                else uniform_prior
            )
            signed = [
                [
                    max(
                        -prior[index]
                        * rational_kernel[index][output]
                        / rational_scales[index],
                        min(
                            prior[index]
                            * rational_kernel[index][output]
                            / rational_scales[index],
                            rationalize(
                                dual.x[
                                    histories + index * outputs + output
                                ]
                            )
                            / smallest_scale,
                        ),
                    )
                    for output in range(outputs)
                ]
                for index in range(histories)
            ]
            candidate = _certificate(
                rational_kernel,
                rational_targets,
                rational_scales,
                best["decoder"],
                prior,
                signed,
                "sparse_normalized",
            )
            if candidate["lower"] > best["lower"]:
                best = candidate
        best["solver_status"] = [int(primal.status), int(dual.status)]
    except (ValueError, OverflowError, ArithmeticError) as error:
        best["solver_diagnostic"] = str(error)

    from .kernel_finito import dual_bayes_certificate

    exact_dual = dual_bayes_certificate(
        rational_kernel,
        rational_targets,
        best["prior"],
        rational_scales,
    )
    joint_repair = _active_exact_primal_dual_vertex(
        rational_kernel,
        rational_targets,
        rational_scales,
        best,
        dual_bayes_certificate,
    )
    if joint_repair is not None:
        return joint_repair
    repair_proposal = dict(best)
    repair_proposal["lower"] = exact_dual["value"]
    repair_proposal["decoder"] = _snap_decoder_to_targets(
        best["decoder"],
        rational_targets,
    )
    repaired = _active_exact_decoder(
        rational_kernel,
        rational_targets,
        rational_scales,
        repair_proposal,
    )
    if repaired is not None:
        best = _certificate(
            rational_kernel,
            rational_targets,
            rational_scales,
            repaired,
            best["prior"],
            exact_dual["signed"],
            "active_exact_repair",
        )
    return best
