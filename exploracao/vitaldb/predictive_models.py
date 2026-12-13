"""Avaliação preditiva secundária, congelada antes da validação."""

from __future__ import annotations

from collections import Counter
from typing import Any, Sequence

from analysis_core import LongitudinalRecord, quantize_map, validate_allocation


def representation_features(
    records: Sequence[LongitudinalRecord],
    allocation: Sequence[int],
) -> list[list[float]]:
    """Probabilidades marginais exatas dos códigos em cada pacote retido."""

    normalized = validate_allocation(allocation)
    matrix: list[list[float]] = []
    for record in records:
        row: list[float] = []
        for packet, bits in enumerate(normalized):
            if bits == 0:
                continue
            counts = Counter(
                quantize_map(record.minutes[packet * 30 + phase], bits)
                for phase in range(30)
            )
            row.extend(counts[code] / 30 for code in range(2**bits))
        matrix.append(row)
    return matrix


def _metrics(targets, predictions) -> dict[str, Any]:
    import numpy as np

    truth = np.asarray(targets, dtype=float)
    predicted = np.asarray(predictions, dtype=float)
    errors = predicted - truth
    design = np.column_stack([np.ones(len(predicted)), predicted])
    intercept, slope = np.linalg.lstsq(design, truth, rcond=None)[0]
    order = np.argsort(truth, kind="stable")
    deciles = []
    for index, members in enumerate(np.array_split(order, 10), start=1):
        if len(members):
            deciles.append(
                {
                    "decile": index,
                    "count": int(len(members)),
                    "observed_mean": float(np.mean(truth[members])),
                    "predicted_mean": float(np.mean(predicted[members])),
                }
            )
    return {
        "mae": float(np.mean(np.abs(errors))),
        "rmse": float(np.sqrt(np.mean(errors**2))),
        "calibration_intercept": float(intercept),
        "calibration_slope": float(slope),
        "target_rank_deciles": deciles,
    }


def evaluate_predictive_models(
    training_records: Sequence[LongitudinalRecord],
    confirmation_records: Sequence[LongitudinalRecord],
    representations: dict[str, Sequence[int]],
    *,
    seed: int = 20261212,
) -> dict[str, Any]:
    import numpy as np
    from sklearn.ensemble import HistGradientBoostingRegressor
    from sklearn.linear_model import RidgeCV
    from sklearn.model_selection import KFold
    from sklearn.pipeline import make_pipeline
    from sklearn.preprocessing import StandardScaler

    training_targets = np.asarray([float(record.target) for record in training_records])
    confirmation_targets = np.asarray([float(record.target) for record in confirmation_records])
    output: dict[str, Any] = {}
    for name, allocation in sorted(representations.items()):
        training = np.asarray(representation_features(training_records, allocation))
        confirmation = np.asarray(representation_features(confirmation_records, allocation))
        folds = KFold(n_splits=5, shuffle=True, random_state=seed)
        ridge = make_pipeline(
            StandardScaler(),
            RidgeCV(
                alphas=np.asarray([0.01, 0.1, 1.0, 10.0, 100.0]),
                cv=folds,
                scoring="neg_mean_absolute_error",
            ),
        )
        boosting = HistGradientBoostingRegressor(
            learning_rate=0.05,
            max_iter=200,
            max_leaf_nodes=15,
            l2_regularization=1.0,
            random_state=seed,
        )
        ridge.fit(training, training_targets)
        boosting.fit(training, training_targets)
        output[name] = {
            "allocation": list(allocation),
            "feature_dimension": int(training.shape[1]),
            "ridge": _metrics(confirmation_targets, ridge.predict(confirmation)),
            "histogram_gradient_boosting": _metrics(
                confirmation_targets,
                boosting.predict(confirmation),
            ),
        }
    return output
