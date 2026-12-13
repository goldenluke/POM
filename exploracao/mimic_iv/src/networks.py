"""Resolução de restrições de diferença; não infere restrições clínicas."""

from __future__ import annotations

from fractions import Fraction as F
from typing import Any


def difference_closure(n: int, edges: list[tuple[int, int, F]]) -> dict[str, Any]:
    if n < 1:
        raise ValueError("n must be positive")
    distance = [[None] * n for _ in range(n)]
    for i in range(n):
        distance[i][i] = F(0)
    for source, target, cost in edges:
        if not 0 <= source < n or not 0 <= target < n or cost < 0:
            raise ValueError("invalid directed budget")
        if distance[source][target] is None or cost < distance[source][target]:
            distance[source][target] = cost
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if distance[i][k] is None or distance[k][j] is None:
                    continue
                candidate = distance[i][k] + distance[k][j]
                if distance[i][j] is None or candidate < distance[i][j]:
                    distance[i][j] = candidate
    negative_cycle = any(distance[i][i] is not None and distance[i][i] < 0 for i in range(n))
    return {"n": n, "edges": len(edges), "negative_cycle": negative_cycle, "closure": distance, "status": "conforme" if not negative_cycle else "violado"}


def no_network_result() -> dict[str, Any]:
    return {"status": "inconclusivo", "reason": "nenhum contrato de transporte entre esquemas foi pré-especificado para o demo; não foram inventadas arestas", "edges": 0}
