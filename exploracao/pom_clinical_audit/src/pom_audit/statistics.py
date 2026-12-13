"""Inferência de piloto separada dos certificados matemáticos."""

from __future__ import annotations

import random
from fractions import Fraction as F
from itertools import combinations
from statistics import mean
from typing import Any, Iterable

from .minimax import fraction_text, solve_kernel


def bootstrap_mean(
    values: Iterable[float],
    seed: int,
    repetitions: int = 10_000,
    confidence: float = 0.95,
) -> dict[str, Any]:
    observations = list(values)
    if len(observations) < 2:
        return {
            "n": len(observations),
            "mean": mean(observations) if observations else None,
            "lower": None,
            "upper": None,
            "repetitions": 0,
            "status": "insufficient_blocks",
        }
    rng = random.Random(seed)
    samples = sorted(mean(rng.choices(observations, k=len(observations))) for _ in range(repetitions))
    tail = (1 - confidence) / 2
    lower = samples[int(tail * repetitions)]
    upper = samples[min(repetitions - 1, int((1 - tail) * repetitions))]
    return {
        "n": len(observations),
        "mean": mean(observations),
        "lower": lower,
        "upper": upper,
        "repetitions": repetitions,
        "status": "percentile_bootstrap_descriptive",
    }


def _delta(kernel: list[list[F]], targets: list[F]) -> tuple[F, F]:
    full = solve_kernel(kernel, targets)
    pairs = [
        solve_kernel([kernel[left], kernel[right]], [targets[left], targets[right]])
        for left, right in combinations(range(len(targets)), 2)
    ]
    pair_lower = max((result["lower"] for result in pairs), default=F(0))
    pair_upper = max((result["upper"] for result in pairs), default=F(0))
    return full["lower"] - pair_upper, full["upper"] - pair_lower


def target_permutation_test(
    kernel: list[list[F]],
    targets: list[F],
    seed: int,
    repetitions: int = 999,
) -> dict[str, Any]:
    observed_lower, observed_upper = _delta(kernel, targets)
    rng = random.Random(seed)
    null_lower: list[F] = []
    for _ in range(repetitions):
        permuted = targets[:]
        rng.shuffle(permuted)
        lower, _ = _delta(kernel, permuted)
        null_lower.append(lower)
    extreme = sum(value >= observed_lower for value in null_lower)
    return {
        "repetitions": repetitions,
        "observed_delta_lower": fraction_text(observed_lower),
        "observed_delta_upper": fraction_text(observed_upper),
        "null_mean_delta_lower": mean(map(float, null_lower)),
        "null_min_delta_lower": float(min(null_lower)),
        "null_max_delta_lower": float(max(null_lower)),
        "upper_tail_p_value": (extreme + 1) / (repetitions + 1),
        "interpretation": "target_permutation_conditional_on_fixed_kernel_geometry",
    }
