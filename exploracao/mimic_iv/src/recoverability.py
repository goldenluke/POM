"""Recuperabilidade minimax, módulo de oscilação e auditoria geométrica finita."""

from __future__ import annotations

from typing import Any

import numpy as np


def _metric_parameters(metric: str) -> tuple[str, bool]:
    """Return base metric and dimension-normalization flag."""
    aliases = {
        "l1": ("l1", False),
        "l1_dim": ("l1", True),
        "l2": ("l2", False),
        "l2_dim": ("l2", True),
    }
    if metric not in aliases:
        raise ValueError(f"unsupported metric: {metric}")
    return aliases[metric]


def _distance_matrix(matrix: list[list[float]], metric: str = "l1") -> np.ndarray:
    if not matrix:
        raise ValueError("invalid finite sample")
    x = np.asarray(matrix, dtype=float)
    if x.ndim != 2 or x.shape[1] == 0 or not np.isfinite(x).all():
        raise ValueError("representation matrix must be finite and rectangular")
    base, normalize_dimension = _metric_parameters(metric)
    delta = np.abs(x[:, None, :] - x[None, :, :])
    if base == "l1":
        distance = delta.sum(axis=2)
        divisor = float(x.shape[1]) if normalize_dimension else 1.0
    else:
        distance = np.sqrt((delta**2).sum(axis=2))
        divisor = float(np.sqrt(x.shape[1])) if normalize_dimension else 1.0
    return distance / divisor


def _validate_sample(matrix: list[list[float]], targets: list[float], identifiers: list[int]) -> None:
    if not matrix or len(matrix) != len(targets) or len(targets) != len(identifiers):
        raise ValueError("invalid finite sample")
    widths = {len(row) for row in matrix}
    if len(widths) != 1 or not widths or min(widths) == 0:
        raise ValueError("representation matrix must be rectangular")
    if not np.isfinite(np.asarray(matrix, dtype=float)).all() or not np.isfinite(np.asarray(targets, dtype=float)).all():
        raise ValueError("finite numeric sample required")


def pair_obstruction(
    matrix: list[list[float]],
    targets: list[float],
    identifiers: list[int],
    L: float,
    metric: str = "l1",
    chunk_size: int = 128,
) -> dict[str, Any]:
    """Finite E_L = 1/2 max_ij (|g_i-g_j|-L d_ij)_+.

    ``L`` is a Lipschitz constant, not a distance threshold. The calculation
    is complete over the supplied finite sample and uses floating-point
    arithmetic only for the representation coordinates and distances.
    """
    _validate_sample(matrix, targets, identifiers)
    if L < 0:
        raise ValueError("L must be nonnegative")
    x = np.asarray(matrix, dtype=float)
    g = np.asarray(targets, dtype=float)
    distance = _distance_matrix(matrix, metric)
    best = 0.0
    witness = None
    for start in range(0, len(g), chunk_size):
        stop = min(start + chunk_size, len(g))
        score = np.abs(g[start:stop, None] - g[None, :]) - float(L) * distance[start:stop]
        local = np.unravel_index(int(np.argmax(score)), score.shape)
        value = float(score[local])
        if value > best:
            best = value
            witness = [int(identifiers[start + int(local[0])]), int(identifiers[int(local[1])])]
    obstruction = max(0.0, best)
    return {
        "L": float(L),
        "metric": metric,
        "records": len(g),
        "dimension": int(x.shape[1]),
        "obstruction": obstruction,
        "E_L": obstruction / 2.0,
        "witness_stay_ids": witness,
        "definition": "0.5*max((abs(target_i-target_j)-L*distance_ij)_+)",
        "numeric_scope": "finite complete-case sample; floating-point evaluation",
    }


def oscillation_obstruction(
    matrix: list[list[float]],
    targets: list[float],
    identifiers: list[int],
    radius: float,
    metric: str = "l1",
) -> dict[str, Any]:
    """Finite modulus omega(r) = max_{d_ij <= r} |g_i-g_j|."""
    _validate_sample(matrix, targets, identifiers)
    if radius < 0:
        raise ValueError("radius must be nonnegative")
    g = np.asarray(targets, dtype=float)
    distance = _distance_matrix(matrix, metric)
    eligible = distance <= float(radius) + 1e-12
    pair_mask = np.triu(eligible, k=1)
    pair_count = int(pair_mask.sum())
    score = np.where(eligible, np.abs(g[:, None] - g[None, :]), -np.inf)
    local = np.unravel_index(int(np.argmax(score)), score.shape)
    value = float(score[local]) if np.isfinite(score[local]) else 0.0
    witness = [int(identifiers[int(local[0])]), int(identifiers[int(local[1])])] if pair_count else None
    return {
        "radius": float(radius),
        "metric": metric,
        "records": len(g),
        "dimension": int(np.asarray(matrix).shape[1]),
        "omega": value,
        "witness_stay_ids": witness,
        "close_pairs": pair_count,
        "definition": "max(abs(target_i-target_j) for distance_ij <= radius)",
        "numeric_scope": "finite complete-case sample; floating-point evaluation",
    }


def _sample_records(records: list[dict[str, Any]], representations: dict[str, dict[str, list[float]]], target_key: str):
    for record in records:
        target = record["targets"][target_key]
        if target["status"] != "observed" or target["value"] is None:
            continue
        for name, vectors in representations.items():
            if name in {"R0", "R7"}:
                continue
            vector = vectors.get(str(record["stay_id"]))
            if vector is not None:
                yield name, int(record["stay_id"]), float(target["value"]), vector


def _matrix_for(records: list[dict[str, Any]], vectors: dict[str, list[float]], target_key: str):
    identifiers: list[int] = []
    targets: list[float] = []
    matrix: list[list[float]] = []
    for record in records:
        target = record["targets"][target_key]
        vector = vectors.get(str(record["stay_id"]))
        if target["status"] == "observed" and target["value"] is not None and vector is not None:
            identifiers.append(int(record["stay_id"]))
            targets.append(float(target["value"]))
            matrix.append(vector)
    return matrix, targets, identifiers


def _monotone_nonincreasing(values: list[float]) -> bool:
    return all(left + 1e-10 >= right for left, right in zip(values, values[1:]))


def _monotone_nondecreasing(values: list[float]) -> bool:
    return all(left <= right + 1e-10 for left, right in zip(values, values[1:]))


def representation_analysis(
    records: list[dict[str, Any]],
    representations: dict[str, dict[str, list[float]]],
    target_key: str = "G1",
    L_values: tuple[float, ...] = (0.5, 1.0, 2.0, 4.0),
) -> dict[str, Any]:
    """Compute E_L and omega on the same finite sample."""
    output: dict[str, Any] = {}
    for name, vectors in representations.items():
        if name in {"R0", "R7"}:
            continue
        matrix, targets, identifiers = _matrix_for(records, vectors, target_key)
        if not matrix:
            output[name] = {"eligible_records": 0, "curves": {}, "oscillation": {}, "monotonicity": {}}
            continue
        e_curves = {str(L): pair_obstruction(matrix, targets, identifiers, L, "l1") for L in L_values}
        omega_curves = {str(L): oscillation_obstruction(matrix, targets, identifiers, L, "l1") for L in L_values}
        e_values = [e_curves[str(L)]["E_L"] for L in L_values]
        omega_values = [omega_curves[str(L)]["omega"] for L in L_values]
        output[name] = {
            "eligible_records": len(matrix),
            "dimension": len(matrix[0]),
            "curves": e_curves,
            "oscillation": omega_curves,
            "monotonicity": {
                "E_L_nonincreasing": _monotone_nonincreasing(e_values),
                "omega_nondecreasing": _monotone_nondecreasing(omega_values),
                "E_L_values": e_values,
                "omega_values": omega_values,
            },
        }
    return output


def _quantiles(values: np.ndarray) -> dict[str, float]:
    if values.size == 0:
        return {key: 0.0 for key in ("min", "q25", "median", "q75", "q90", "q95", "q99", "max")}
    return {key: float(value) for key, value in {
        "min": np.min(values),
        "q25": np.quantile(values, 0.25),
        "median": np.quantile(values, 0.50),
        "q75": np.quantile(values, 0.75),
        "q90": np.quantile(values, 0.90),
        "q95": np.quantile(values, 0.95),
        "q99": np.quantile(values, 0.99),
        "max": np.max(values),
    }.items()}


def geometry_analysis(
    records: list[dict[str, Any]],
    representations: dict[str, dict[str, list[float]]],
    target_key: str = "G1",
    radii: tuple[float, ...] = (0.5, 1.0, 2.0, 4.0),
) -> dict[str, Any]:
    """Compare raw and dimension-normalized L1/L2 geometries.

    The function reports distance distributions, close-pair counts and both
    minimax E_L and empirical omega(r), without selecting a metric by outcome.
    """
    output: dict[str, Any] = {}
    metric_names = ("l1", "l1_dim", "l2", "l2_dim")
    for name, vectors in representations.items():
        if name in {"R0", "R7"}:
            continue
        matrix, targets, identifiers = _matrix_for(records, vectors, target_key)
        if not matrix:
            continue
        output[name] = {"eligible_records": len(matrix), "dimension": len(matrix[0]), "metrics": {}}
        for metric in metric_names:
            distances = _distance_matrix(matrix, metric)
            pair_distances = distances[np.triu_indices(len(matrix), k=1)]
            e_curves = {str(radius): pair_obstruction(matrix, targets, identifiers, radius, metric) for radius in radii}
            omega_curves = {str(radius): oscillation_obstruction(matrix, targets, identifiers, radius, metric) for radius in radii}
            output[name]["metrics"][metric] = {
                "distance_distribution": _quantiles(pair_distances),
                "close_pairs": {str(radius): int((pair_distances <= radius + 1e-12).sum()) for radius in radii},
                "E_L": e_curves,
                "omega": omega_curves,
            }
    return output


def minimum_lipschitz(matrix: list[list[float]], targets: list[float], tolerance: float, metric: str = "l1") -> float | None:
    if not matrix:
        return None
    x = np.asarray(matrix, dtype=float)
    g = np.asarray(targets, dtype=float)
    distance = _distance_matrix(matrix, metric)
    numerator = np.maximum(np.abs(g[:, None] - g[None, :]) - 2 * float(tolerance), 0.0)
    with np.errstate(divide="ignore", invalid="ignore"):
        ratios = np.where(distance > 0, numerator / distance, 0.0)
    if np.any((distance == 0) & (numerator > 0)):
        return None
    return float(np.max(ratios))
