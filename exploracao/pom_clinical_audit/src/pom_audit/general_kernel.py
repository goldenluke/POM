"""Dualidade e certificados exatos para kernels estocásticos finitos.

O módulo é independente do solucionador numérico. Uma mistura dual proposta é
avaliada coluna a coluna por medianas ponderadas em aritmética racional. Um par
primal--dual só é declarado ótimo quando os valores recomputados coincidem.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations
from typing import Any, Callable, Iterable, Sequence


RationalLike = F | int | str


def _fraction(value: RationalLike) -> F:
    if isinstance(value, bool):
        raise TypeError("valores booleanos não são coeficientes racionais")
    if isinstance(value, float):
        return F(str(value))
    return F(value)


def normalize_problem(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    scales: Sequence[RationalLike] | None = None,
) -> tuple[list[list[F]], list[F], list[F]]:
    """Valida e converte uma instância POM finita para ``Fraction``."""

    rational_kernel = [[_fraction(value) for value in row] for row in kernel]
    rational_targets = [_fraction(value) for value in targets]
    if not rational_kernel or not rational_targets or len(rational_kernel) != len(rational_targets):
        raise ValueError("família vazia ou dimensões incompatíveis")
    width = len(rational_kernel[0])
    if width == 0:
        raise ValueError("alfabeto de saídas vazio")
    if any(
        len(row) != width
        or any(value < 0 for value in row)
        or sum(row, F(0)) != 1
        for row in rational_kernel
    ):
        raise ValueError("kernel deve ser estocástico linha a linha")
    rational_scales = (
        [F(1)] * len(rational_targets)
        if scales is None
        else [_fraction(value) for value in scales]
    )
    if len(rational_scales) != len(rational_targets) or any(value <= 0 for value in rational_scales):
        raise ValueError("cada histórico deve possuir escala estritamente positiva")
    return rational_kernel, rational_targets, rational_scales


def weighted_median_interval(
    values: Sequence[RationalLike],
    weights: Sequence[RationalLike],
) -> tuple[F, F]:
    """Intervalo exato dos minimizadores de ``sum w_i |x-g_i|``.

    Quando todos os pesos são nulos, retorna o intervalo canônico entre o
    menor e o maior valor informado; a função objetivo é então identicamente
    nula nesse intervalo e fora dele.
    """

    points = [_fraction(value) for value in values]
    masses = [_fraction(value) for value in weights]
    if not points or len(points) != len(masses) or any(value < 0 for value in masses):
        raise ValueError("valores e pesos incompatíveis")
    grouped: dict[F, F] = {}
    for point, mass in zip(points, masses):
        grouped[point] = grouped.get(point, F(0)) + mass
    ordered = sorted(grouped.items())
    total = sum(masses, F(0))
    if total == 0:
        return min(points), max(points)
    half = total / 2
    cumulative = F(0)
    lower: F | None = None
    upper: F | None = None
    for point, mass in ordered:
        cumulative += mass
        if lower is None and cumulative >= half:
            lower = point
        if cumulative > half:
            upper = point
            break
    if lower is None or upper is None:
        raise ArithmeticError("mediana ponderada não pôde ser determinada")
    return lower, upper


def weighted_median_solution(
    values: Sequence[RationalLike],
    weights: Sequence[RationalLike],
) -> dict[str, Any]:
    """Produz mediana, subgradiente balanceado e valor mínimo exatos."""

    points = [_fraction(value) for value in values]
    masses = [_fraction(value) for value in weights]
    lower, upper = weighted_median_interval(points, masses)
    median = (lower + upper) / 2
    signed = [F(0)] * len(points)
    ties: list[int] = []
    for index, (point, mass) in enumerate(zip(points, masses)):
        if point < median:
            signed[index] = -mass
        elif point > median:
            signed[index] = mass
        else:
            ties.append(index)
    if ties:
        desired = -sum(signed, F(0))
        tie_mass = sum((masses[index] for index in ties), F(0))
        if desired < -tie_mass or desired > tie_mass:
            raise ArithmeticError("condição de mediana violada")
        for index in ties:
            signed[index] = -masses[index]
        remaining = desired + tie_mass
        for index in ties:
            increment = min(2 * masses[index], remaining)
            signed[index] += increment
            remaining -= increment
        if remaining != 0:
            raise ArithmeticError("subgradiente de empate não balanceado")
    if sum(signed, F(0)) != 0:
        raise ArithmeticError("subgradiente de mediana não balanceado")
    value = sum(
        (mass * abs(median - point) for point, mass in zip(points, masses)),
        F(0),
    )
    dual_value = sum((point * signed_value for point, signed_value in zip(points, signed)), F(0))
    if value != dual_value:
        raise ArithmeticError("identidade primal--dual da mediana falhou")
    return {
        "interval": (lower, upper),
        "median": median,
        "signed": signed,
        "value": value,
    }


def dual_bayes_certificate(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    prior: Sequence[RationalLike],
    scales: Sequence[RationalLike] | None = None,
) -> dict[str, Any]:
    """Avalia exatamente a função dual por medianas ponderadas."""

    rational_kernel, rational_targets, rational_scales = normalize_problem(kernel, targets, scales)
    rational_prior = [_fraction(value) for value in prior]
    histories = len(rational_targets)
    outputs = len(rational_kernel[0])
    if len(rational_prior) != histories or any(value < 0 for value in rational_prior):
        raise ValueError("mistura dual incompatível")
    if sum(rational_prior, F(0)) != 1:
        raise ValueError("mistura dual deve somar um")

    decoder: list[F] = []
    signed = [[F(0)] * outputs for _ in range(histories)]
    column_values: list[F] = []
    median_intervals: list[tuple[F, F]] = []
    for output in range(outputs):
        weights = [
            rational_prior[index]
            * rational_kernel[index][output]
            / rational_scales[index]
            for index in range(histories)
        ]
        solution = weighted_median_solution(rational_targets, weights)
        decoder.append(solution["median"])
        column_values.append(solution["value"])
        median_intervals.append(solution["interval"])
        for index, value in enumerate(solution["signed"]):
            signed[index][output] = value

    value = sum(column_values, F(0))
    signed_value = sum(
        (
            rational_targets[index] * signed[index][output]
            for index in range(histories)
            for output in range(outputs)
        ),
        F(0),
    )
    if value != signed_value:
        raise ArithmeticError("certificado dual por colunas inconsistente")
    if any(sum((signed[index][output] for index in range(histories)), F(0)) != 0 for output in range(outputs)):
        raise ArithmeticError("balanço dual por saída violado")
    if any(
        abs(signed[index][output])
        > rational_prior[index] * rational_kernel[index][output] / rational_scales[index]
        for index in range(histories)
        for output in range(outputs)
    ):
        raise ArithmeticError("capacidade dual violada")
    return {
        "value": value,
        "prior": rational_prior,
        "support": [index for index, mass in enumerate(rational_prior) if mass > 0],
        "bayes_decoder": decoder,
        "median_intervals": median_intervals,
        "column_values": column_values,
        "signed": signed,
    }


def primal_risk(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    decoder: Sequence[RationalLike],
    scales: Sequence[RationalLike] | None = None,
) -> dict[str, Any]:
    """Recomputa exatamente as perdas e o risco de um decodificador."""

    rational_kernel, rational_targets, rational_scales = normalize_problem(kernel, targets, scales)
    rational_decoder = [_fraction(value) for value in decoder]
    if len(rational_decoder) != len(rational_kernel[0]):
        raise ValueError("decodificador incompatível com o alfabeto")
    losses = [
        sum(
            (
                rational_kernel[index][output]
                * abs(rational_decoder[output] - rational_targets[index])
                for output in range(len(rational_decoder))
            ),
            F(0),
        )
        / rational_scales[index]
        for index in range(len(rational_targets))
    ]
    return {
        "value": max(losses),
        "losses": losses,
        "decoder": rational_decoder,
        "active": [index for index, loss in enumerate(losses) if loss == max(losses)],
    }


def verify_minimax_certificate(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    decoder: Sequence[RationalLike],
    prior: Sequence[RationalLike],
    scales: Sequence[RationalLike] | None = None,
) -> dict[str, Any]:
    """Verifica um par primal--dual sem chamar qualquer otimizador."""

    primal = primal_risk(kernel, targets, decoder, scales)
    dual = dual_bayes_certificate(kernel, targets, prior, scales)
    gap = primal["value"] - dual["value"]
    if gap < 0:
        raise ArithmeticError("limite dual excede o risco primal")
    optimal = gap == 0
    complementary = all(
        primal["losses"][index] == primal["value"] for index in dual["support"]
    )
    decoder_is_bayes = sum(
        (
            dual["prior"][index] * primal["losses"][index]
            for index in range(len(dual["prior"]))
        ),
        F(0),
    ) == dual["value"]
    return {
        "lower": dual["value"],
        "upper": primal["value"],
        "gap": gap,
        "optimal": optimal,
        "prior_support": dual["support"],
        "active_histories": primal["active"],
        "complementary_slackness": complementary if optimal else False,
        "decoder_is_bayes_for_prior": decoder_is_bayes if optimal else False,
        "primal": primal,
        "dual": dual,
    }


def verify_solver_result(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    result: dict[str, Any],
    scales: Sequence[RationalLike] | None = None,
) -> dict[str, Any]:
    """Reavalia ``decoder`` e ``prior`` publicados por um solucionador."""

    if "decoder" not in result or "prior" not in result:
        raise ValueError("resultado não contém testemunhas primal e dual")
    return verify_minimax_certificate(
        kernel,
        targets,
        result["decoder"],
        result["prior"],
        scales,
    )


def support_witness_from_certificate(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    decoder: Sequence[RationalLike],
    prior: Sequence[RationalLike],
    scales: Sequence[RationalLike] | None = None,
) -> dict[str, Any]:
    """Converte o suporte de um certificado ótimo em testemunha exata."""

    rational_kernel, rational_targets, rational_scales = normalize_problem(kernel, targets, scales)
    full = verify_minimax_certificate(
        rational_kernel,
        rational_targets,
        decoder,
        prior,
        rational_scales,
    )
    if not full["optimal"]:
        raise ValueError("o suporte só é testemunha quando o certificado é ótimo")
    support = full["prior_support"]
    restricted = verify_minimax_certificate(
        [rational_kernel[index] for index in support],
        [rational_targets[index] for index in support],
        decoder,
        [full["dual"]["prior"][index] for index in support],
        [rational_scales[index] for index in support],
    )
    if not restricted["optimal"] or restricted["lower"] != full["lower"]:
        raise ArithmeticError("o suporte dual não preservou o valor global")
    return {
        "indices": support,
        "risk": full["lower"],
        "full_certificate": full,
        "restricted_certificate": restricted,
    }


def helly_witness_bound(histories: int, outputs: int) -> int:
    """Limite universal ``min(n, |V| + 1)`` para alguma testemunha."""

    if histories < 1 or outputs < 1:
        raise ValueError("dimensões devem ser positivas")
    return min(histories, outputs + 1)


def critical_witness_by_enumeration(
    kernel: Sequence[Sequence[RationalLike]],
    targets: Sequence[RationalLike],
    scales: Sequence[RationalLike] | None = None,
    *,
    solver: Callable[[list[list[F]], list[F], list[F]], dict[str, Any]] | None = None,
    max_histories: int = 12,
) -> dict[str, Any]:
    """Determina a ordem crítica em instâncias pequenas por enumeração exata.

    O solucionador é usado apenas para propor certificados. Cada resultado é
    revalidado por :func:`verify_solver_result`; gaps positivos são rejeitados.
    """

    rational_kernel, rational_targets, rational_scales = normalize_problem(kernel, targets, scales)
    histories = len(rational_targets)
    if histories > max_histories:
        raise ValueError("enumeração excede o limite declarado")
    if solver is None:
        from .minimax import solve_kernel

        solver = lambda k, g, s: solve_kernel(k, g, s)
    full_result = solver(rational_kernel, rational_targets, rational_scales)
    full_certificate = verify_solver_result(
        rational_kernel,
        rational_targets,
        full_result,
        rational_scales,
    )
    if not full_certificate["optimal"]:
        raise ArithmeticError("risco global não foi certificado exatamente")
    global_risk = full_certificate["lower"]
    calls = 1
    for order in range(1, helly_witness_bound(histories, len(rational_kernel[0])) + 1):
        for subset in combinations(range(histories), order):
            sub_kernel = [rational_kernel[index] for index in subset]
            sub_targets = [rational_targets[index] for index in subset]
            sub_scales = [rational_scales[index] for index in subset]
            result = solver(sub_kernel, sub_targets, sub_scales)
            certificate = verify_solver_result(
                sub_kernel,
                sub_targets,
                result,
                sub_scales,
            )
            calls += 1
            if certificate["optimal"] and certificate["lower"] == global_risk:
                local_support = certificate["prior_support"]
                support = tuple(subset[index] for index in local_support)
                return {
                    "critical_order": len(support),
                    "witness": support,
                    "risk": global_risk,
                    "solver_calls": calls,
                    "helly_bound": helly_witness_bound(histories, len(rational_kernel[0])),
                    "certificate": certificate,
                }
    raise ArithmeticError("nenhuma testemunha foi encontrada dentro do limite de Helly")


def rational_summary(certificate: dict[str, Any]) -> dict[str, Any]:
    """Converte o núcleo de um certificado para um registro serializável."""

    return {
        "lower": str(certificate["lower"]),
        "upper": str(certificate["upper"]),
        "gap": str(certificate["gap"]),
        "optimal": bool(certificate["optimal"]),
        "prior_support": list(certificate["prior_support"]),
        "active_histories": list(certificate["active_histories"]),
        "complementary_slackness": bool(certificate["complementary_slackness"]),
        "decoder_is_bayes_for_prior": bool(certificate["decoder_is_bayes_for_prior"]),
    }
