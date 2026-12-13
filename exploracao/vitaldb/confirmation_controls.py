"""Controles secundários congelados para a etapa confirmatória."""

from __future__ import annotations

from collections import Counter
from fractions import Fraction as F
from typing import Any, Sequence

from analysis_core import LongitudinalRecord, phase_state, validate_allocation
from pom_audit.general_kernel import verify_solver_result
from pom_audit.minimax import solve_kernel


def fixed_phase_risk(
    records: Sequence[LongitudinalRecord],
    allocation: Sequence[int],
    *,
    phase: int = 0,
    scale: F = F(1, 20),
) -> F:
    groups: dict[tuple[int, ...], list[F]] = {}
    for record in records:
        groups.setdefault(phase_state(record, allocation, phase), []).append(record.target)
    return max(
        ((max(targets) - min(targets)) / (2 * scale) for targets in groups.values()),
        default=F(0),
    )


def phase_revealed_block(
    records: Sequence[LongitudinalRecord],
    allocation: Sequence[int],
    *,
    scale: F = F(1, 20),
) -> dict[str, Any]:
    normalized = validate_allocation(allocation)
    distributions = [
        Counter((phase,) + phase_state(record, normalized, phase) for phase in range(30))
        for record in records
    ]
    alphabet = tuple(sorted({state for distribution in distributions for state in distribution}))
    positions = {state: index for index, state in enumerate(alphabet)}
    kernel = []
    for distribution in distributions:
        row = [F(0)] * len(alphabet)
        for state, count in distribution.items():
            row[positions[state]] = F(count, 30)
        kernel.append(row)
    targets = [record.target for record in records]
    scales = [scale] * len(records)
    result = solve_kernel(kernel, targets, scales)
    certificate = verify_solver_result(kernel, targets, result, scales)
    if not certificate["optimal"]:
        raise ArithmeticError("controle de fase revelada sem certificado exato")
    return {
        "risk": certificate["lower"],
        "states": len(alphabet),
        "certificate": certificate,
    }
