"""Independent exact verifier for published finite POM certificates.

This module does not call the optimization solver. It checks row masses,
primal feasibility, dual capacities, flow balance, and recomputes the lower
and upper bounds from the published rational certificate.
"""

from __future__ import annotations

import json
from fractions import Fraction as F
from pathlib import Path
from typing import Any


def _fraction(value: str | int | float | F) -> F:
    if isinstance(value, F):
        return value
    return F(value) if isinstance(value, int) else F(str(value))


def _parse_matrix(matrix: list[list[str]]) -> list[list[F]]:
    return [[_fraction(value) for value in row] for row in matrix]


def verify_certificate(kernel: list[list[F]], targets: list[F], scales: list[F], payload: dict[str, Any]) -> dict[str, Any]:
    n = len(targets)
    m = len(kernel[0])
    if len(kernel) != n or len(scales) != n or any(len(row) != m for row in kernel):
        raise ValueError("certificate dimensions do not match kernel")
    if any(value < 0 for row in kernel for value in row) or any(sum(row, F(0)) != 1 for row in kernel):
        raise ValueError("kernel row mass is not exact")
    decoder = [_fraction(value) for value in payload["decoder_exact"]]
    prior = [_fraction(value) for value in payload["prior_exact"]]
    signed = _parse_matrix(payload["signed_exact"])
    flow = [_fraction(value) for value in payload.get("flow_exact", [])]
    residual = [_fraction(value) for value in payload.get("residual_exact", [])]
    if len(decoder) != m or len(prior) != n or len(signed) != n or any(len(row) != m for row in signed):
        raise ValueError("certificate witness shape is invalid")
    if any(value < 0 for value in prior) or sum(prior, F(0)) != 1:
        raise ValueError("dual mixture is not a probability vector")
    lo, hi = min(targets), max(targets)
    if any(value < lo or value > hi for value in decoder):
        raise ValueError("decoder leaves target interval")
    if any(abs(signed[i][v]) > prior[i] * kernel[i][v] / scales[i] for i in range(n) for v in range(m)):
        raise ValueError("dual capacity violated")
    recomputed_residual = [-sum(signed[i][v] for i in range(n)) for v in range(m)]
    if flow:
        raise ValueError("independent verifier currently accepts only the edge-free certificate")
    if residual != recomputed_residual:
        raise ValueError("published residual differs from recomputed residual")
    lower = sum(targets[i] * signed[i][v] for i in range(n) for v in range(m))
    lower = max(F(0), lower + sum(min(value * lo, value * hi) for value in recomputed_residual))
    upper = max(sum(kernel[i][v] * abs(decoder[v] - targets[i]) for v in range(m)) / scales[i] for i in range(n))
    gap = upper - lower
    expected = (_fraction(payload["lower_exact"]), _fraction(payload["upper_exact"]), _fraction(payload["gap_exact"]))
    if (lower, upper, gap) != expected:
        raise ValueError("published bounds do not match independent recomputation")
    return {
        "lower_exact": str(lower),
        "upper_exact": str(upper),
        "gap_exact": str(gap),
        "dual_feasible": recomputed_residual == [F(0)] * m,
        "row_mass_exact": True,
        "prior_support": [index for index, value in enumerate(prior) if value > 0],
    }


def verify_published_problem(path: str | Path) -> dict[str, Any]:
    artifact = json.loads(Path(path).read_text(encoding="utf-8"))
    kernel = _parse_matrix(artifact["kernel_exact"])
    targets = [_fraction(value) for value in artifact["targets_exact"]]
    scales = [_fraction(value) for value in artifact["scales_exact"]]
    results = {}
    for name, entry in artifact["certificates"].items():
        subset = [int(value) for value in entry["subset_indices"]]
        sub_kernel = [kernel[index] for index in subset]
        sub_targets = [targets[index] for index in subset]
        sub_scales = [scales[index] for index in subset]
        results[name] = verify_certificate(sub_kernel, sub_targets, sub_scales, entry["certificate"])
    global_result = results["global"]
    pair_result = results["pair_witness"]
    strict_excess = _fraction(global_result["lower_exact"]) > _fraction(pair_result["upper_exact"])
    expected_excess = _fraction(artifact["excess_lower_minus_pair_upper_exact"])
    if expected_excess != _fraction(global_result["lower_exact"]) - _fraction(pair_result["upper_exact"]):
        raise ValueError("published collective excess does not match certificates")
    return {
        "status": "conforme" if strict_excess else "inconclusivo",
        "certificate_count": len(results),
        "global": global_result,
        "pair": pair_result,
        "strict_collective_excess": strict_excess,
        "excess_exact": str(expected_excess),
        "minimal_collective_subset": artifact.get("minimal_collective_subset"),
        "structure": artifact.get("structure", {}),
        "subset_count": artifact.get("subset_count"),
        "expected_subset_count": artifact.get("expected_subset_count"),
    }
