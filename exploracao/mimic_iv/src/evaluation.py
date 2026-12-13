"""Comparadores convencionais, separação por sujeito e métricas descritivas."""

from __future__ import annotations

import math
from typing import Any

import numpy as np
from sklearn.linear_model import Ridge


def split_subjects(records: list[dict[str, Any]], seed: int, fractions: dict[str, float]) -> dict[str, list[int]]:
    subjects = sorted({int(record["subject_id"]) for record in records})
    rng = np.random.default_rng(seed)
    rng.shuffle(subjects)
    n = len(subjects)
    n_train = int(round(n * fractions["train"]))
    n_valid = int(round(n * fractions["validation"]))
    return {"train": sorted(subjects[:n_train]), "validation": sorted(subjects[n_train:n_train + n_valid]), "test": sorted(subjects[n_train + n_valid:])}


def target_split_counts(records: list[dict[str, Any]], split: dict[str, list[int]], target_key: str) -> dict[str, dict[str, int]]:
    """Report observed, censored and missing target counts by subject split."""
    subjects = {name: set(values) for name, values in split.items()}
    output: dict[str, dict[str, int]] = {}
    for name, members in subjects.items():
        subset = [record for record in records if int(record["subject_id"]) in members]
        counts = {"records": len(subset), "observed": 0, "censored": 0, "missing_or_insufficient": 0}
        for record in subset:
            status = record["targets"][target_key]["status"]
            if status == "observed":
                counts["observed"] += 1
            elif "censored" in status:
                counts["censored"] += 1
            else:
                counts["missing_or_insufficient"] += 1
        output[name] = counts
    return output


def _metrics(actual: np.ndarray, predicted: np.ndarray) -> dict[str, float]:
    error = predicted - actual
    return {"n": int(len(actual)), "mae": float(np.mean(np.abs(error))), "rmse": float(np.sqrt(np.mean(error**2))), "max_abs_error": float(np.max(np.abs(error))) if len(error) else None}


def conventional_comparison(records: list[dict[str, Any]], representations: dict[str, dict[str, list[float]]], split: dict[str, list[int]], target_key: str = "G1") -> dict[str, Any]:
    by_subject = {name: set(values) for name, values in split.items()}
    output: dict[str, Any] = {"target": target_key, "split": split, "models": {}}
    for name, vectors in representations.items():
        if name not in {"R1", "R2", "R3", "R4", "R5"}:
            continue
        train = [(record, vectors.get(str(record["stay_id"]))) for record in records if int(record["subject_id"]) in by_subject["train"] and record["targets"][target_key]["status"] == "observed"]
        test = [(record, vectors.get(str(record["stay_id"]))) for record in records if int(record["subject_id"]) in by_subject["test"] and record["targets"][target_key]["status"] == "observed"]
        train = [(record, vector) for record, vector in train if vector is not None]
        test = [(record, vector) for record, vector in test if vector is not None]
        if not train or not test:
            output["models"][name] = {"status": "insufficient"}
            continue
        x_train = np.asarray([vector for _, vector in train], dtype=float)
        y_train = np.asarray([record["targets"][target_key]["value"] for record, _ in train], dtype=float)
        x_test = np.asarray([vector for _, vector in test], dtype=float)
        y_test = np.asarray([record["targets"][target_key]["value"] for record, _ in test], dtype=float)
        mean_pred = np.repeat(np.mean(y_train), len(y_test))
        ridge = Ridge(alpha=1.0).fit(x_train, y_train)
        ridge_pred = ridge.predict(x_test)
        output["models"][name] = {"status": "computed", "train_n": len(y_train), "test_n": len(y_test), "constant_train_mean": _metrics(y_test, mean_pred), "ridge": _metrics(y_test, ridge_pred)}
    return output
