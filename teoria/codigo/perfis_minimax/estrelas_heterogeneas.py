"""Perfis exatos e certificados de estrelas estocásticas heterogêneas."""

from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations
from typing import Any, Sequence

from .kernel_finito import normalize_problem, verify_minimax_certificate


def _fraction(value: Any) -> F:
    if isinstance(value, bool):
        raise TypeError("booleano não é coeficiente racional")
    if isinstance(value, float):
        return F(str(value))
    return F(value)


def _star_data(
    weights: Sequence[Any],
    targets: Sequence[Any],
    center_scale: Any = 1,
    scales: Sequence[Any] | None = None,
) -> tuple[list[F], list[F], F, list[F]]:
    rational_weights = [_fraction(value) for value in weights]
    rational_targets = [_fraction(value) for value in targets]
    rational_center_scale = _fraction(center_scale)
    rational_scales = (
        [F(1)] * len(rational_weights)
        if scales is None
        else [_fraction(value) for value in scales]
    )
    if (
        not rational_weights
        or len(rational_weights) != len(rational_targets)
        or len(rational_weights) != len(rational_scales)
        or min(rational_weights) <= 0
        or sum(rational_weights, F(0)) != 1
        or rational_center_scale <= 0
        or min(rational_scales) <= 0
    ):
        raise ValueError("pesos, alvos ou escalas inválidos")
    return (
        rational_weights,
        rational_targets,
        rational_center_scale,
        rational_scales,
    )


def _relative_star_data(
    weights: Sequence[Any],
    targets: Sequence[Any],
    center_scale: Any = 1,
    scales: Sequence[Any] | None = None,
    center_target: Any = 0,
) -> tuple[list[F], list[F], F, list[F], F]:
    w, b, s0, s = _star_data(weights, targets, center_scale, scales)
    center = _fraction(center_target)
    return w, [value - center for value in b], s0, s, center


def subset_ratio(
    weights: Sequence[Any],
    targets: Sequence[Any],
    leaves: Sequence[int],
    center_scale: Any = 1,
    scales: Sequence[Any] | None = None,
    center_target: Any = 0,
) -> F:
    """Razão exata da subfamília formada pelo centro e pelas folhas dadas."""

    w, b, s0, s, _ = _relative_star_data(
        weights, targets, center_scale, scales, center_target
    )
    selected = tuple(leaves)
    if (
        len(set(selected)) != len(selected)
        or any(type(index) is not int or not 0 <= index < len(w) for index in selected)
    ):
        raise ValueError("subconjunto de folhas inválido")
    numerator = sum((w[index] * abs(b[index]) for index in selected), F(0))
    denominator = s0 + sum((w[index] * s[index] for index in selected), F(0))
    return numerator / denominator


def normal_form(
    weights: Sequence[Any],
    targets: Sequence[Any],
    center_scale: Any = 1,
    scales: Sequence[Any] | None = None,
    center_target: Any = 0,
) -> dict[str, Any]:
    """Forma normal q_j=w_j s_j e rho_j=|b_j-c|/s_j."""

    w, b, s0, s, center = _relative_star_data(
        weights, targets, center_scale, scales, center_target
    )
    return {
        "weights": w,
        "relative_targets": b,
        "center_scale": s0,
        "scales": s,
        "center_target": center,
        "center_mass": s0,
        "leaf_masses": [w[index] * s[index] for index in range(len(w))],
        "relative_contrasts": [
            abs(b[index]) / s[index] for index in range(len(w))
        ],
    }


def marginal(
    weights: Sequence[Any],
    targets: Sequence[Any],
    leaves: Sequence[int],
    new_leaf: int,
    center_scale: Any = 1,
    scales: Sequence[Any] | None = None,
    center_target: Any = 0,
) -> F:
    """Incremento exato ao acrescentar uma folha à razão."""

    data = normal_form(weights, targets, center_scale, scales, center_target)
    selected = tuple(leaves)
    if (
        type(new_leaf) is not int
        or not 0 <= new_leaf < len(data["leaf_masses"])
        or new_leaf in selected
        or len(set(selected)) != len(selected)
        or any(
            type(index) is not int or not 0 <= index < len(data["leaf_masses"])
            for index in selected
        )
    ):
        raise ValueError("folha ou subconjunto inválido")
    q0 = data["center_mass"]
    q = data["leaf_masses"]
    rho = data["relative_contrasts"]
    current_mass = q0 + sum((q[index] for index in selected), F(0))
    current = sum(
        (q[index] * rho[index] for index in selected), F(0)
    ) / current_mass
    gain = q[new_leaf] * (rho[new_leaf] - current) / (
        current_mass + q[new_leaf]
    )
    direct = subset_ratio(
        weights,
        targets,
        selected + (new_leaf,),
        center_scale,
        scales,
        center_target,
    ) - subset_ratio(
        weights,
        targets,
        selected,
        center_scale,
        scales,
        center_target,
    )
    if gain != direct:
        raise ArithmeticError("identidade marginal inconsistente")
    return gain


def global_prefix(
    weights: Sequence[Any],
    targets: Sequence[Any],
    center_scale: Any = 1,
    scales: Sequence[Any] | None = None,
    center_target: Any = 0,
) -> dict[str, Any]:
    """Obtém o risco global ordenando os contrastes relativos."""

    data = normal_form(weights, targets, center_scale, scales, center_target)
    order = sorted(
        range(len(data["leaf_masses"])),
        key=lambda index: (-data["relative_contrasts"][index], index),
    )
    numerator = F(0)
    denominator = data["center_mass"]
    prefixes: list[tuple[int, ...]] = [()]
    values = [F(0)]
    current: list[int] = []
    for index in order:
        current.append(index)
        numerator += data["leaf_masses"][index] * data["relative_contrasts"][index]
        denominator += data["leaf_masses"][index]
        prefixes.append(tuple(sorted(current)))
        values.append(numerator / denominator)
    risk = max(values)
    best = values.index(risk)
    active = tuple(
        index
        for index in range(len(order))
        if data["relative_contrasts"][index] > risk
    )
    tied = tuple(
        index
        for index in range(len(order))
        if data["relative_contrasts"][index] == risk
    )
    return {
        "risk": risk,
        "witness": prefixes[best],
        "active": active,
        "tied": tied,
        "prefixes": prefixes,
        "values": values,
    }


def residual(
    weights: Sequence[Any],
    targets: Sequence[Any],
    value: Any | None = None,
    center_scale: Any = 1,
    scales: Sequence[Any] | None = None,
    center_target: Any = 0,
) -> F:
    """Avalia exatamente a equação residual do risco global."""

    w, b, s0, s, _ = _relative_star_data(
        weights, targets, center_scale, scales, center_target
    )
    risk = (
        global_prefix(weights, targets, center_scale, scales, center_target)["risk"]
        if value is None
        else _fraction(value)
    )
    return sum(
        (
            w[index] * max(F(0), abs(b[index]) - risk * s[index])
            for index in range(len(w))
        ),
        F(0),
    ) - risk * s0


def exact_profile(
    weights: Sequence[Any],
    targets: Sequence[Any],
    center_scale: Any = 1,
    scales: Sequence[Any] | None = None,
    center_target: Any = 0,
) -> dict[str, Any]:
    """Calcula todo o perfil em O(m^3 log(m+1)) operações aritméticas."""

    w, b, s0, s, _ = _relative_star_data(
        weights, targets, center_scale, scales, center_target
    )
    leaves = len(w)
    intercepts = [w[index] * abs(b[index]) for index in range(leaves)]
    slopes = [w[index] * s[index] for index in range(leaves)]
    endpoint = max(abs(b[index]) / s[index] for index in range(leaves))
    breakpoints = {F(0), endpoint}
    breakpoints.update(
        intercepts[index] / slopes[index] for index in range(leaves)
    )
    for left, right in combinations(range(leaves), 2):
        if slopes[left] == slopes[right]:
            continue
        crossing = (intercepts[left] - intercepts[right]) / (
            slopes[left] - slopes[right]
        )
        if 0 <= crossing <= endpoint:
            breakpoints.add(crossing)
    cuts = sorted(breakpoints)
    samples = cuts + [(left + right) / 2 for left, right in zip(cuts, cuts[1:])]
    best = [F(0)] * (leaves + 1)
    witness_references: list[tuple[int, int] | None] = [None] * (leaves + 1)
    for sample_index, sample in enumerate(samples):
        order = sorted(
            range(leaves),
            key=lambda index: (
                -(intercepts[index] - sample * slopes[index]),
                index,
            ),
        )
        numerator = F(0)
        denominator = s0
        selected: list[int] = []
        for index in order:
            if intercepts[index] - sample * slopes[index] <= 0:
                break
            selected.append(index)
            numerator += intercepts[index]
            denominator += slopes[index]
            cardinality = len(selected)
            candidate = numerator / denominator
            if candidate > best[cardinality]:
                best[cardinality] = candidate
                witness_references[cardinality] = (sample_index, cardinality)
    for cardinality in range(1, leaves + 1):
        if best[cardinality - 1] >= best[cardinality]:
            best[cardinality] = best[cardinality - 1]
            witness_references[cardinality] = witness_references[cardinality - 1]
    witnesses: list[tuple[int, ...]] = [()]
    for reference in witness_references[1:]:
        if reference is None:
            witnesses.append(())
            continue
        sample_index, cardinality = reference
        sample = samples[sample_index]
        order = sorted(
            range(leaves),
            key=lambda index: (
                -(intercepts[index] - sample * slopes[index]),
                index,
            ),
        )
        witnesses.append(
            tuple(
                sorted(
                    index
                    for index in order[:cardinality]
                    if intercepts[index] - sample * slopes[index] > 0
                )
            )
        )
    risk = best[-1]
    active = tuple(
        index for index in range(leaves) if abs(b[index]) > risk * s[index]
    )
    critical_order = 1 + len(active) if risk else 1
    if best[critical_order - 1] != risk or (
        critical_order > 1 and best[critical_order - 2] >= risk
    ):
        raise ArithmeticError("ordem crítica inconsistente")
    return {
        "profile": best,
        "witnesses": witnesses,
        "risk": risk,
        "critical_order": critical_order,
        "active": active,
        "breakpoints": len(cuts),
    }


def global_witness_family(
    weights: Sequence[Any],
    targets: Sequence[Any],
    center_scale: Any = 1,
    scales: Sequence[Any] | None = None,
    center_target: Any = 0,
) -> dict[str, Any]:
    """Caracteriza todos os subconjuntos que atingem o risco global."""

    w, b, s0, s, _ = _relative_star_data(
        weights, targets, center_scale, scales, center_target
    )
    result = exact_profile(w, b, s0, s)
    risk = result["risk"]
    active = tuple(
        index for index in range(len(w)) if abs(b[index]) > risk * s[index]
    )
    tied = tuple(
        index for index in range(len(w)) if abs(b[index]) == risk * s[index]
    )
    return {
        "risk": risk,
        "critical_order": result["critical_order"],
        "active": active,
        "tied": tied,
        "minimum_leaf_witness": active,
        "ratio_maximizer_count": 2 ** len(tied) if risk else None,
        "global_witness_count": 2 ** (len(w) - len(active)) if risk else None,
        "classification": "global_family_threshold" if risk else "zero_risk_degenerate",
    }


def certificate(
    weights: Sequence[Any],
    targets: Sequence[Any],
    leaves: Sequence[int] | None = None,
    center_scale: Any = 1,
    scales: Sequence[Any] | None = None,
    center_target: Any = 0,
) -> dict[str, Any]:
    """Constrói e verifica um certificado primal--dual para uma subfamília."""

    w, b, s0, s, center = _relative_star_data(
        weights, targets, center_scale, scales, center_target
    )
    selected = tuple(range(len(w))) if leaves is None else tuple(leaves)
    if (
        len(set(selected)) != len(selected)
        or any(type(index) is not int or not 0 <= index < len(w) for index in selected)
    ):
        raise ValueError("subconjunto de folhas inválido")
    active = list(selected)
    while True:
        risk = subset_ratio(w, b, active, s0, s)
        reduced = [index for index in active if abs(b[index]) > risk * s[index]]
        if reduced == active:
            break
        active = reduced
    risk = subset_ratio(w, b, active, s0, s)
    sign = lambda value: (value > 0) - (value < 0)
    decoder = [
        center + sign(b[index]) * max(F(0), abs(b[index]) - risk * s[index])
        if index in selected
        else center
        for index in range(len(w))
    ]
    kernel = [w] + [
        [F(int(output == index)) for output in range(len(w))]
        for index in selected
    ]
    family_targets = [center] + [center + b[index] for index in selected]
    family_scales = [s0] + [s[index] for index in selected]
    denominator = s0 + sum((w[index] * s[index] for index in active), F(0))
    prior = [s0 / denominator] + [
        w[index] * s[index] / denominator if index in active else F(0)
        for index in selected
    ]
    verified = verify_minimax_certificate(
        kernel,
        family_targets,
        decoder,
        prior,
        family_scales,
    )
    if not verified["optimal"] or verified["lower"] != risk:
        raise ArithmeticError("certificado da estrela não fechou gap racional zero")
    return {
        **verified,
        "decoder": decoder,
        "prior": prior,
        "signed": verified["dual"]["signed"],
        "active": tuple(active),
        "leaves": selected,
    }


def approximate_order(profile: Sequence[Any], tolerance: Any = 0) -> int:
    """Primeira ordem cujo déficit para o risco global não excede a tolerância."""

    values = [_fraction(value) for value in profile]
    epsilon = _fraction(tolerance)
    if (
        not values
        or values[0] != 0
        or epsilon < 0
        or any(left > right for left, right in zip(values, values[1:]))
    ):
        raise ValueError("perfil ou tolerância inválidos")
    return next(
        index + 1
        for index, value in enumerate(values)
        if values[-1] - value <= epsilon
    )


def trimmed_prior_bound(
    kernel: Sequence[Sequence[Any]],
    targets: Sequence[Any],
    decoder: Sequence[Any],
    prior: Sequence[Any],
    keep: Sequence[int],
    scales: Sequence[Any] | None = None,
) -> dict[str, Any]:
    """Deriva uma cota inferior ao restringir um certificado global."""

    rational_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    selected = tuple(keep)
    if (
        not selected
        or len(set(selected)) != len(selected)
        or any(type(index) is not int or not 0 <= index < len(rational_targets) for index in selected)
    ):
        raise ValueError("índices retidos inválidos")
    verified = verify_minimax_certificate(
        rational_kernel,
        rational_targets,
        decoder,
        prior,
        rational_scales,
    )
    if not verified["optimal"]:
        raise ValueError("o certificado global deve ser ótimo")
    rational_prior = verified["dual"]["prior"]
    mass = sum((rational_prior[index] for index in selected), F(0))
    if mass <= 0:
        raise ValueError("a massa retida deve ser positiva")
    diameter = max(rational_targets) - min(rational_targets)
    excluded = sum(
        (
            rational_prior[index] * diameter / rational_scales[index]
            for index in range(len(rational_targets))
            if index not in selected
        ),
        F(0),
    )
    lower = max(F(0), (verified["lower"] - excluded) / mass)
    return {
        "lower": lower,
        "global_risk": verified["upper"],
        "tolerance": verified["upper"] - lower,
        "mass": mass,
        "keep": selected,
    }

