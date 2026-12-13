"""Contratos representacionais e semânticos aplicados aos históricos."""

from __future__ import annotations

from collections import Counter
from datetime import timedelta
from typing import Any

from .cohort import ICUStay
from .typed_history import Event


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


def audit_histories(stays: list[ICUStay], histories: dict[int, list[Event]], input_window_hours: float) -> dict[str, Any]:
    counters = Counter()
    unit_counts = Counter()
    statuses = Counter()
    for stay in stays:
        events = histories.get(stay.stay_id, [])
        expected_subject = stay.subject_id
        ordered = sorted(events, key=lambda event: event.tau)
        counters["histories"] += 1
        counters["events"] += len(events)
        counters["temporal_disorder"] += int(events != ordered)
        row_ids = [str(event.p.get("row_id")) for event in events]
        counters["duplicate_provenance_keys"] += int(len(row_ids) != len(set(row_ids)))
        for event in events:
            variable = str(event.m.get("variable"))
            value = event.m.get("value")
            unit_counts[f"{variable}|{event.m.get('unit', '')}"] += 1
            statuses[event.sigma] += 1
            counters["identity_mismatch"] += int(event.i != expected_subject or event.u != stay.hadm_id or event.v != stay.stay_id)
            if value is None or variable not in RANGES:
                counters["missing_or_unknown_domain"] += 1
            elif not (RANGES[variable][0] <= float(value) <= RANGES[variable][1]):
                counters["out_of_declared_range"] += 1
            counters["missing_provenance"] += int(not event.p)
            counters["missing_acquisition_time"] += int(event.a is None)
            if event.tau > stay.intime + timedelta(hours=input_window_hours):
                counters["events_after_input_window"] += 1
    return {"counts": dict(counters), "units": dict(unit_counts), "semantic_states": dict(statuses), "contracts": {"identity": "conforme" if not counters["identity_mismatch"] else "violado", "temporal_order": "conforme" if not counters["temporal_disorder"] else "violado", "provenance": "conforme" if not counters["missing_provenance"] else "violado", "acquisition_time": "inconclusivo" if counters["missing_acquisition_time"] else "conforme", "declared_ranges": "conforme" if not counters["out_of_declared_range"] else "violado"}}
