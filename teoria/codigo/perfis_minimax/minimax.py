"""Solução certificada do problema minimax finito escalar."""

from __future__ import annotations

from fractions import Fraction as F
from typing import Any, Sequence

from .kernel_finito import normalize_problem
from .solucionador_finito import hybrid_recovery


def solve_kernel(
    kernel: Sequence[Sequence[Any]],
    targets: Sequence[Any],
    scales: Sequence[Any] | None = None,
) -> dict[str, Any]:
    """Resolve uma instância finita e devolve testemunhas primal e dual."""

    rational_kernel, rational_targets, rational_scales = normalize_problem(
        kernel, targets, scales
    )
    if len(set(rational_targets)) == 1:
        decoder = [rational_targets[0]] * len(rational_kernel[0])
        return {
            "lower": F(0),
            "upper": F(0),
            "gap": F(0),
            "decoder": decoder,
            "prior": [F(1)] + [F(0)] * (len(rational_targets) - 1),
            "optimal": True,
            "method": "analytical_zero",
        }
    return hybrid_recovery(
        rational_kernel,
        rational_targets,
        rational_scales,
    )

