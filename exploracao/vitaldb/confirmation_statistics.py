"""Estatísticas confirmatórias determinísticas para diferenças por bloco."""

from __future__ import annotations

import math
import random
from fractions import Fraction as F
from typing import Sequence


def mean_fraction(values: Sequence[F]) -> F:
    if not values:
        raise ValueError("amostra vazia")
    return sum(values, F(0)) / len(values)


def paired_differences(selected: Sequence[F], reference: Sequence[F]) -> list[F]:
    if not selected or len(selected) != len(reference):
        raise ValueError("vetores pareados incompatíveis")
    return [left - right for left, right in zip(selected, reference)]


def bootstrap_percentile_interval(
    differences: Sequence[F],
    *,
    seed: int,
    replicates: int = 10_000,
) -> tuple[F, F]:
    """Intervalo nearest-rank de 2,5% e 97,5% para a média pareada."""

    if not differences or replicates < 40:
        raise ValueError("bootstrap insuficiente")
    generator = random.Random(seed)
    count = len(differences)
    means = sorted(
        sum((differences[generator.randrange(count)] for _ in range(count)), F(0)) / count
        for _ in range(replicates)
    )
    lower_rank = math.ceil(F(25, 1000) * replicates) - 1
    upper_rank = math.ceil(F(975, 1000) * replicates) - 1
    return means[lower_rank], means[upper_rank]


def exact_two_sided_sign_pvalue(differences: Sequence[F]) -> F:
    positive = sum(value > 0 for value in differences)
    negative = sum(value < 0 for value in differences)
    nonzero = positive + negative
    if nonzero == 0:
        return F(1)
    tail = min(positive, negative)
    probability = F(
        2 * sum(math.comb(nonzero, index) for index in range(tail + 1)),
        2**nonzero,
    )
    return min(F(1), probability)


def outcome(interval: tuple[F, F], complete_blocks: int, minimum_blocks: int) -> str:
    if complete_blocks < minimum_blocks:
        return "inconclusive"
    lower, upper = interval
    if upper < 0:
        return "positive"
    if lower > 0:
        return "unfavorable"
    return "null"
