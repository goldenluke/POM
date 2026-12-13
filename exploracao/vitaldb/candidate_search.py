"""Busca finita sob orçamento fixo, separada do solucionador minimax."""

from __future__ import annotations

import random
from fractions import Fraction as F
from typing import Any, Callable, Sequence

from analysis_core import LongitudinalRecord, conflict_scores, valid_allocations, validate_allocation


Allocation = tuple[int, ...]
Evaluation = dict[str, Any]
Evaluator = Callable[[Allocation], Evaluation]


def neighbors(allocation: Sequence[int]) -> list[Allocation]:
    current = validate_allocation(allocation)
    output: set[Allocation] = set()
    for donor in range(len(current)):
        if current[donor] == 0:
            continue
        for receiver in range(len(current)):
            if donor == receiver or current[receiver] == 2:
                continue
            proposal = list(current)
            proposal[donor] -= 1
            proposal[receiver] += 1
            output.add(validate_allocation(proposal))
    return sorted(output)


def evaluation_key(evaluation: Evaluation) -> tuple[F, Allocation]:
    return evaluation["mean_risk"], tuple(evaluation["allocation"])


def guided_search(
    blocks: Sequence[Sequence[LongitudinalRecord]],
    evaluate: Evaluator,
    *,
    initial: Allocation = (1, 1, 1, 1, 1, 1, 1, 1),
    maximum_evaluations: int = 50,
    beam_width: int = 5,
) -> list[Evaluation]:
    """Gera candidatas por conflitos duais; a ordenação final usa risco exato."""

    if maximum_evaluations < 1 or beam_width < 1:
        raise ValueError("orçamentos de busca devem ser positivos")
    first = evaluate(validate_allocation(initial))
    evaluated: dict[Allocation, Evaluation] = {tuple(first["allocation"]): first}
    expanded: set[Allocation] = set()
    frontier = [tuple(first["allocation"])]
    while len(evaluated) < maximum_evaluations:
        proposals: dict[Allocation, tuple[F, Allocation]] = {}
        for allocation in frontier:
            evaluation = evaluated[allocation]
            scores = conflict_scores(blocks, evaluation)
            for proposal in neighbors(allocation):
                if proposal in evaluated:
                    continue
                changed = [
                    index
                    for index, (left, right) in enumerate(zip(allocation, proposal))
                    if left != right
                ]
                donor = next(index for index in changed if proposal[index] < allocation[index])
                receiver = next(index for index in changed if proposal[index] > allocation[index])
                priority = scores[donor] - scores[receiver]
                key = (priority, proposal)
                if proposal not in proposals or key < proposals[proposal]:
                    proposals[proposal] = key
            expanded.add(allocation)
        if not proposals:
            unexpanded = [allocation for allocation in evaluated if allocation not in expanded]
            if not unexpanded:
                break
            frontier = sorted(
                unexpanded,
                key=lambda allocation: evaluation_key(evaluated[allocation]),
            )[:beam_width]
            continue
        remaining = maximum_evaluations - len(evaluated)
        chosen = sorted(proposals, key=lambda proposal: proposals[proposal])[
            : min(beam_width, remaining)
        ]
        for proposal in chosen:
            evaluation = evaluate(proposal)
            evaluated[tuple(evaluation["allocation"])] = evaluation
        frontier = sorted(
            (allocation for allocation in evaluated if allocation not in expanded),
            key=lambda allocation: evaluation_key(evaluated[allocation]),
        )[:beam_width]
    return sorted(evaluated.values(), key=evaluation_key)


def random_catalog(seed: int, size: int) -> list[Allocation]:
    candidates = valid_allocations()
    if size < 1 or size > len(candidates):
        raise ValueError("tamanho da amostra aleatória inválido")
    return sorted(random.Random(seed).sample(candidates, size))
