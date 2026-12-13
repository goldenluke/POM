"""Rotinas racionais que espelham o escalonador executável em Lean."""

from __future__ import annotations

from enum import Enum
from fractions import Fraction
from typing import Callable, Iterable, TypeVar


Candidate = TypeVar("Candidate")
RationalLike = Fraction | int | str


class BilateralDecision(str, Enum):
    DISCARD = "discard"
    ACCEPT = "accept"
    REFINE = "refine"


def _fraction(value: RationalLike) -> Fraction:
    return value if isinstance(value, Fraction) else Fraction(value)


def bilateral_decision(
    lower: RationalLike,
    upper: RationalLike,
    incumbent: RationalLike,
) -> BilateralDecision:
    """Mesma ordem de ramos de ``PerfisMinimax.bilateralDecision``."""

    rational_lower = _fraction(lower)
    rational_upper = _fraction(upper)
    rational_incumbent = _fraction(incumbent)
    if rational_incumbent <= rational_lower:
        return BilateralDecision.DISCARD
    if rational_upper < rational_incumbent:
        return BilateralDecision.ACCEPT
    return BilateralDecision.REFINE


def executable_bilateral_survivors(
    candidates: Iterable[Candidate],
    lower: Callable[[Candidate], RationalLike],
    upper: Callable[[Candidate], RationalLike],
    incumbent: RationalLike,
) -> tuple[Candidate, ...]:
    """Filtro estável correspondente a ``executableBilateralSurvivors``."""

    return tuple(
        candidate
        for candidate in candidates
        if bilateral_decision(
            lower(candidate), upper(candidate), incumbent
        )
        is not BilateralDecision.DISCARD
    )


def _first_argmin(
    candidates: tuple[Candidate, ...],
    value: Callable[[Candidate], RationalLike],
) -> Candidate:
    """Primeiro mínimo, reproduzindo o desempate de ``List.argmin``."""

    return min(candidates, key=lambda candidate: _fraction(value(candidate)))


def certified_scheduler_choice(
    candidates: Iterable[Candidate],
    lower: Callable[[Candidate], RationalLike],
    upper: Callable[[Candidate], RationalLike],
    epsilon: RationalLike,
) -> Candidate | None:
    """Escolha e critério de parada idênticos ao escalonador Lean."""

    ordered = tuple(candidates)
    if not ordered:
        return None
    upper_candidate = _first_argmin(ordered, upper)
    lower_candidate = _first_argmin(ordered, lower)
    gap = _fraction(upper(upper_candidate)) - _fraction(lower(lower_candidate))
    return upper_candidate if gap <= _fraction(epsilon) else None


def global_bilateral_gap(
    candidates: Iterable[Candidate],
    lower: Callable[[Candidate], RationalLike],
    upper: Callable[[Candidate], RationalLike],
) -> Fraction | None:
    """Gap entre a menor cota superior e a menor cota inferior."""

    ordered = tuple(candidates)
    if not ordered:
        return None
    upper_candidate = _first_argmin(ordered, upper)
    lower_candidate = _first_argmin(ordered, lower)
    return _fraction(upper(upper_candidate)) - _fraction(lower(lower_candidate))
