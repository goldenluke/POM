"""Recuperadores tabulares treinados sem acesso a identificadores ou dados brutos."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from statistics import mean, median
from typing import Any, Iterable

import numpy as np
from sklearn.ensemble import HistGradientBoostingRegressor
from sklearn.linear_model import Ridge
from sklearn.neural_network import MLPRegressor

from .data import PatientRecord
from .representations import Channel, RepresentationConfig, observable_distribution, state_features


@dataclass
class ConstantRegressor:
    value: float

    def predict(self, features: np.ndarray) -> np.ndarray:
        return np.full(len(features), self.value, dtype=float)


def expanded_design(
    records: Iterable[PatientRecord],
    config: RepresentationConfig,
    channel: Channel,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    features: list[list[float]] = []
    targets: list[float] = []
    weights: list[float] = []
    for record in records:
        distribution = observable_distribution(record, config, channel)
        for state, probability in distribution.items():
            features.append(state_features(state))
            targets.append(float(record.target))
            weights.append(float(probability))
    return np.asarray(features), np.asarray(targets), np.asarray(weights)


def expected_patient_errors(
    model: Any,
    records: Iterable[PatientRecord],
    config: RepresentationConfig,
    channel: Channel,
) -> list[float]:
    output = []
    for record in records:
        distribution = observable_distribution(record, config, channel)
        states = list(distribution)
        features = np.asarray([state_features(state) for state in states])
        predictions = np.clip(np.asarray(model.predict(features), dtype=float), 0.0, 1.0)
        target = float(record.target)
        output.append(sum(float(distribution[state]) * abs(prediction - target) for state, prediction in zip(states, predictions)))
    return output


def model_metrics(
    model: Any,
    records: Iterable[PatientRecord],
    config: RepresentationConfig,
    channel: Channel,
    block_size: int = 8,
) -> dict[str, float | int | None]:
    errors = expected_patient_errors(model, records, config, channel)
    ordered = sorted(errors)

    def percentile(probability: float) -> float | None:
        if not ordered:
            return None
        position = probability * (len(ordered) - 1)
        lower = int(position)
        upper = min(len(ordered) - 1, lower + 1)
        weight = position - lower
        return ordered[lower] * (1 - weight) + ordered[upper] * weight

    block_maxima = [max(errors[index : index + block_size]) for index in range(0, len(errors) - block_size + 1, block_size)]
    return {
        "patients": len(errors),
        "mae": mean(errors) if errors else None,
        "median_absolute_error": median(errors) if errors else None,
        "p90_absolute_error": percentile(0.90),
        "p95_absolute_error": percentile(0.95),
        "maximum_absolute_error": max(errors, default=None),
        "mean_block_maximum": mean(block_maxima) if block_maxima else None,
    }


def train_model_suite(
    train: Iterable[PatientRecord],
    validation: Iterable[PatientRecord],
    config: RepresentationConfig,
    channel: Channel,
    seed: int,
) -> dict[str, dict[str, Any]]:
    train_records = tuple(train)
    validation_records = tuple(validation)
    X, y, weights = expanded_design(train_records, config, channel)
    if len(train_records) < 2:
        raise ValueError("amostra de treino insuficiente")
    suite: dict[str, dict[str, Any]] = {}

    constant = ConstantRegressor(float(median([record.target for record in train_records])))
    suite["training_median"] = {
        "model": constant,
        "hyperparameters": {"value": constant.value},
        "validation": model_metrics(constant, validation_records, config, channel),
    }

    ridge_candidates = []
    for alpha in (0.01, 0.1, 1.0, 10.0):
        model = Ridge(alpha=alpha)
        model.fit(X, y, sample_weight=weights)
        metrics = model_metrics(model, validation_records, config, channel)
        ridge_candidates.append((float(metrics["mae"]), alpha, model, metrics))
    _, alpha, ridge, ridge_validation = min(ridge_candidates, key=lambda item: (item[0], item[1]))
    suite["ridge"] = {
        "model": ridge,
        "hyperparameters": {"alpha": alpha},
        "validation": ridge_validation,
    }

    boosting = HistGradientBoostingRegressor(
        loss="absolute_error",
        learning_rate=0.05,
        max_iter=150,
        max_leaf_nodes=7,
        min_samples_leaf=max(2, min(20, len(train_records) // 3)),
        random_state=seed,
    )
    boosting.fit(X, y, sample_weight=weights)
    suite["hist_gradient_boosting"] = {
        "model": boosting,
        "hyperparameters": boosting.get_params(),
        "validation": model_metrics(boosting, validation_records, config, channel),
    }

    mlp = MLPRegressor(
        hidden_layer_sizes=(16, 8),
        activation="relu",
        alpha=0.01,
        learning_rate_init=0.005,
        max_iter=1000,
        random_state=seed,
        early_stopping=False,
    )
    mlp.fit(X, y, sample_weight=weights)
    suite["mlp"] = {
        "model": mlp,
        "hyperparameters": {
            "hidden_layer_sizes": [16, 8],
            "activation": "relu",
            "alpha": 0.01,
            "learning_rate_init": 0.005,
            "max_iter": 1000,
            "seed": seed,
        },
        "validation": model_metrics(mlp, validation_records, config, channel),
    }
    return suite


def ridge_validation_mae(
    train: Iterable[PatientRecord],
    validation: Iterable[PatientRecord],
    config: RepresentationConfig,
    channel: Channel,
) -> tuple[float, float]:
    X, y, weights = expanded_design(train, config, channel)
    candidates = []
    for alpha in (0.01, 0.1, 1.0, 10.0):
        model = Ridge(alpha=alpha)
        model.fit(X, y, sample_weight=weights)
        score = model_metrics(model, validation, config, channel)["mae"]
        candidates.append((float(score), alpha))
    return min(candidates)
