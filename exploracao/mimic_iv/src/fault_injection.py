"""Falhas controladas sobre artefatos de teste e contratos EAL."""

from __future__ import annotations

import copy
import datetime as dt
import hashlib
from typing import Any


EXPECTED_UNITS = {
    "creatinine": "mg/dL",
    "bun": "mg/dL",
    "sodium": "mEq/L",
    "potassium": "mEq/L",
    "chloride": "mEq/L",
    "bicarbonate": "mEq/L",
    "heart_rate": "bpm",
    "sbp": "mmHg",
    "dbp": "mmHg",
    "urine_output": "ml",
}
RANGES = {
    "creatinine": (0.0, 30.0),
    "bun": (0.0, 250.0),
    "sodium": (80.0, 220.0),
    "potassium": (1.0, 15.0),
    "chloride": (50.0, 170.0),
    "bicarbonate": (1.0, 80.0),
    "heart_rate": (10.0, 300.0),
    "sbp": (20.0, 300.0),
    "dbp": (10.0, 200.0),
    "urine_output": (0.0, 10000.0),
}


def _check_events(events: list[dict[str, Any]], input_cutoff: str, expected_subject: int | None = None) -> dict[str, bool]:
    timestamps = [event.get("tau") for event in events]
    ids = [event.get("p", {}).get("row_id") for event in events]
    invalid_semantics = False
    zero_sentinel = False
    quality_invalid = False
    association_mismatch = False
    for event in events:
        variable = str(event.get("m", {}).get("variable", ""))
        value = event.get("m", {}).get("value")
        unit = event.get("m", {}).get("unit")
        if variable in EXPECTED_UNITS and unit != EXPECTED_UNITS[variable]:
            invalid_semantics = True
        if variable in RANGES and isinstance(value, (int, float)) and not (RANGES[variable][0] <= float(value) <= RANGES[variable][1]):
            invalid_semantics = True
        if variable in {"creatinine", "bun", "sodium", "potassium", "chloride", "bicarbonate"} and value == 0 and event.get("sigma") == "observed":
            zero_sentinel = True
        if event.get("q", {}).get("valid") is False or event.get("sigma") == "invalid":
            quality_invalid = True
        if expected_subject is not None and event.get("i") != expected_subject:
            association_mismatch = True
    distinct_observations = {(event.get("tau"), event.get("m", {}).get("variable"), event.get("m", {}).get("value")) for event in events}
    compression_collision = len(distinct_observations) < len(events)
    return {
        "future_leakage": any(timestamp > input_cutoff for timestamp in timestamps if timestamp),
        "duplicate_events": len(ids) != len(set(ids)),
        "temporal_disorder": timestamps != sorted(timestamps),
        "missing_provenance": any(not event.get("p") for event in events),
        "missing_semantic_state": any(event.get("sigma") not in {"observed", "invalid", "missing"} for event in events),
        "unit_or_range_violation": invalid_semantics,
        "zero_as_absence": zero_sentinel,
        "invalid_quality": quality_invalid,
        "association_mismatch": association_mismatch,
        "compression_collision": compression_collision,
        "altered_artifact_marker": any(event.get("p", {}).get("artifact_sha256") == "altered" for event in events),
    }


def run_fault_matrix(example_events: list[dict[str, Any]], input_cutoff: str) -> dict[str, Any]:
    expected_subject = int(example_events[0]["i"]) if example_events else None
    baseline = _check_events(example_events, input_cutoff, expected_subject)
    cases: dict[str, list[dict[str, Any]]] = {}
    for name in ("unit_conversion", "absence_to_zero", "future_leakage", "duplicate", "time_reorder", "association", "noise", "compression", "file_alteration", "provenance_omission", "simultaneous"):
        mutated = copy.deepcopy(example_events)
        if name == "unit_conversion" and mutated:
            mutated[0]["m"]["value"] = float(mutated[0]["m"]["value"]) * 88.4
        elif name == "absence_to_zero" and mutated:
            mutated[0]["m"]["value"] = 0.0
            mutated[0]["sigma"] = "observed"
        elif name == "future_leakage" and mutated:
            mutated[0]["tau"] = (dt.datetime.fromisoformat(input_cutoff) + dt.timedelta(hours=1)).isoformat(sep=" ")
        elif name == "duplicate" and mutated:
            mutated.append(copy.deepcopy(mutated[0]))
        elif name == "time_reorder":
            mutated.reverse()
        elif name == "association" and mutated:
            mutated[0]["i"] = int(mutated[0].get("i", 0)) + 1
        elif name == "noise" and mutated:
            mutated[0]["q"]["valid"] = False
            mutated[0]["sigma"] = "invalid"
        elif name == "compression" and len(mutated) > 1:
            mutated[1]["tau"] = mutated[0]["tau"]
            mutated[1]["m"] = copy.deepcopy(mutated[0]["m"])
        elif name == "file_alteration" and mutated:
            mutated[0]["p"]["artifact_sha256"] = "altered"
        elif name == "provenance_omission" and mutated:
            mutated[0]["p"] = {}
        elif name == "simultaneous" and mutated:
            mutated[0]["p"] = {}
            mutated.append(copy.deepcopy(mutated[0]))
        detected = _check_events(mutated, input_cutoff, expected_subject)
        cases[name] = [{"contract": contract, "detected": bool(value)} for contract, value in detected.items() if value != baseline.get(contract, False)]
    return {"baseline_contracts": baseline, "cases": cases, "scope": "synthetic mutation tests over one extracted event sequence; not a clinical error rate"}
