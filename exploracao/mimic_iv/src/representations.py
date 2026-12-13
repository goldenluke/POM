"""Construção de alvos e representações R0--R7 sem usar informação futura."""

from __future__ import annotations

import hashlib
import math
import statistics
from collections import defaultdict
from dataclasses import dataclass
from datetime import timedelta
from typing import Any

import numpy as np

from .cohort import ICUStay
from .typed_history import Event, hours_since, window


VARIABLES = ("creatinine", "bun", "sodium", "potassium", "chloride", "bicarbonate", "heart_rate", "sbp", "dbp", "urine_output")
LAB_VARIABLES = VARIABLES[:6]


@dataclass(frozen=True)
class Target:
    name: str
    value: float | None
    status: str
    coverage_hours: float
    event_count: int

    def as_record(self) -> dict[str, Any]:
        return {"name": self.name, "value": self.value, "status": self.status, "coverage_hours": self.coverage_hours, "event_count": self.event_count}


def _valid_values(events: list[Event], variable: str) -> list[Event]:
    return [event for event in events if event.m["variable"] == variable and event.sigma == "observed" and float(event.m["value"]) == float(event.m["value"])]


def _target_max(events: list[Event], start, end, variable: str, stay: ICUStay, target_name: str | None = None) -> Target:
    values = _valid_values(list(window(events, start, end)), variable)
    requested_hours = (end - start).total_seconds() / 3600.0
    available_hours = max(0.0, min(requested_hours, (stay.outtime - start).total_seconds() / 3600.0))
    coverage = available_hours
    if stay.outtime < end:
        status = "censored_horizon" if values else "missing_and_censored"
    elif not values:
        status = "missing"
    else:
        status = "observed"
    return Target(target_name or f"max_{variable}", max((float(event.m["value"]) for event in values), default=None), status, coverage, len(values))


def _target_change(events: list[Event], start, end, variable: str, stay: ICUStay) -> Target:
    values = _valid_values(list(window(events, start, end)), variable)
    coverage = min((end - start).total_seconds() / 3600.0, stay.los_hours)
    if len(values) < 2:
        status = "censored_or_insufficient" if stay.los_hours < (end - start).total_seconds() / 3600.0 else "insufficient"
        return Target(f"change_{variable}", None, status, coverage, len(values))
    ordered = sorted(values, key=lambda event: event.tau)
    return Target(f"change_{variable}", float(ordered[-1].m["value"]) - float(ordered[0].m["value"]), "observed", coverage, len(values))


def build_targets(stay: ICUStay, events: list[Event]) -> dict[str, Target]:
    t0 = stay.intime
    urine_window = window(events, t0, t0 + timedelta(hours=24))
    return {
        "G0": _target_max(events, t0, t0 + timedelta(hours=6), "creatinine", stay, "max_creatinine_0_6h"),
        "G1": _target_max(events, t0, t0 + timedelta(hours=24), "creatinine", stay, "max_creatinine_0_24h"),
        "G2": _target_change(events, t0, t0 + timedelta(hours=24), "creatinine", stay),
        "G3": Target("urine_output_24h", sum(float(event.m["value"]) for event in urine_window if event.m["variable"] == "urine_output"), "observed" if any(event.m["variable"] == "urine_output" for event in urine_window) else "missing", min(24.0, stay.los_hours), sum(event.m["variable"] == "urine_output" for event in urine_window)),
        "G4": _target_max(events, t0 + timedelta(hours=6), t0 + timedelta(hours=24), "creatinine", stay, "max_creatinine_6_24h"),
        "G5": _target_max(events, t0 + timedelta(hours=24), t0 + timedelta(hours=48), "creatinine", stay, "max_creatinine_24_48h"),
    }


def _stats(values: list[float]) -> tuple[float, float, float, float, float]:
    if not values:
        return (0.0,) * 5
    return (statistics.fmean(values), min(values), max(values), statistics.median(values), statistics.pstdev(values) if len(values) > 1 else 0.0)


def _event_values(events: list[Event], start, end) -> dict[str, list[Event]]:
    grouped: dict[str, list[Event]] = defaultdict(list)
    for event in window(events, start, end):
        if event.m["variable"] in VARIABLES and event.sigma == "observed":
            grouped[event.m["variable"]].append(event)
    return grouped


def _scaled(value: float, variable: str, scales: dict[str, float]) -> float:
    return value / float(scales.get(variable, 1.0))


def encode_representation(events: list[Event], stay: ICUStay, name: str, config: dict[str, Any]) -> tuple[list[float], list[str]]:
    """Return a fixed numerical vector and its coordinate labels.

    All coordinates use a priori scales from config. Missing measurements are
    represented by a zero value plus an explicit mask coordinate in R4/R5.
    This is a representation choice, not a claim that zero is a biological
    measurement.
    """
    start = stay.intime
    end = start + timedelta(hours=float(config["input_window_hours"]))
    grouped = _event_values(events, start, end)
    scales = config["representation_scales"]
    labels: list[str] = []
    vector: list[float] = []

    if name == "R0":
        # R0 remains the typed event sequence; this deterministic digest is a
        # provenance handle, not a replacement for the sequence itself.
        payload = "|".join(f"{event.tau.isoformat()}:{event.m['variable']}:{event.m['value']}:{event.m['unit']}" for event in sorted(events, key=lambda item: item.tau))
        digest = int(hashlib.sha256(payload.encode()).hexdigest()[:12], 16) / float(16**12)
        return [digest, float(len(events))], ["typed_sequence_digest", "typed_event_count"]

    if name == "R1":
        for variable in VARIABLES:
            values = grouped.get(variable, [])
            latest = max(values, key=lambda event: event.tau) if values else None
            vector.append(_scaled(float(latest.m["value"]), variable, scales) if latest else 0.0)
            labels.append(f"latest:{variable}")
        return vector, labels

    if name in {"R2", "R4", "R5"}:
        for variable in VARIABLES:
            values = [float(event.m["value"]) for event in grouped.get(variable, [])]
            stats = _stats(values)
            for stat_name, value in zip(("mean", "min", "max", "median", "sd"), stats):
                vector.append(_scaled(value, variable, scales) if values else 0.0)
                labels.append(f"{stat_name}:{variable}")
            if name == "R4":
                vector.append(1.0 if values else 0.0)
                labels.append(f"mask:{variable}")
                span = (max(event.tau for event in grouped[variable]) - min(event.tau for event in grouped[variable])).total_seconds() / 3600.0 if len(values) > 1 else 0.0
                vector.append(span / 6.0)
                labels.append(f"span6h:{variable}")
        return vector, labels

    if name == "R3":
        for hour in range(6):
            bucket_start = start + timedelta(hours=hour)
            bucket_end = bucket_start + timedelta(hours=1)
            bucket = _event_values(events, bucket_start, bucket_end)
            for variable in VARIABLES:
                values = [float(event.m["value"]) for event in bucket.get(variable, [])]
                vector.append(_scaled(statistics.fmean(values), variable, scales) if values else 0.0)
                labels.append(f"hour{hour}:{variable}")
        return vector, labels

    if name == "R7":
        # R7 is represented by its deterministic quantized base state here;
        # the stochastic kernel is built separately in pom.py.
        selected = ("creatinine", "bun", "urine_output")
        quant = config["pom_kernel"]["quantization"]
        for variable in selected:
            values = grouped.get(variable, [])
            latest = max(values, key=lambda event: event.tau) if values else None
            vector.append(round(float(latest.m["value"]) / float(quant[variable])) if latest else 0.0)
            labels.append(f"quantized_latest:{variable}")
            vector.append(1.0 if latest else 0.0)
            labels.append(f"mask:{variable}")
        return vector, labels
    raise ValueError(f"unknown representation {name}")


def build_dataset(stays: list[ICUStay], histories: dict[int, list[Event]], config: dict[str, Any]) -> dict[str, Any]:
    records: list[dict[str, Any]] = []
    representations = {name: {} for name in ("R0", "R1", "R2", "R3", "R4", "R5", "R7")}
    labels: dict[str, list[str]] = {}
    for stay in stays:
        events = histories.get(stay.stay_id, [])
        targets = build_targets(stay, events)
        record = {"subject_id": stay.subject_id, "hadm_id": stay.hadm_id, "stay_id": stay.stay_id, "intime": stay.intime.isoformat(sep=" "), "los_hours": stay.los_hours, "targets": {key: value.as_record() for key, value in targets.items()}}
        records.append(record)
        for name in representations:
            vector, coordinate_labels = encode_representation(events, stay, name, config)
            representations[name][str(stay.stay_id)] = vector
            labels.setdefault(name, coordinate_labels)
    return {
        "records": records,
        "representations": representations,
        "coordinate_labels": labels,
        "variable_order": list(VARIABLES),
        "input_window_hours": config["input_window_hours"],
        "target_windows": {"G0": [0, 6], "G1": [0, 24], "G4": [6, 24], "G5": [24, 48]},
    }
