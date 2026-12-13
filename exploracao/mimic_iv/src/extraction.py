"""Extração de eventos renais, sinais vitais, diurese e entradas de UTI."""

from __future__ import annotations

import datetime as dt
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

from .cohort import ICUStay, parse_time
from .io import iter_rows, parse_float
from .typed_history import Event, hours_since


LAB_VARIABLES = {"creatinine", "bun", "sodium", "potassium", "chloride", "bicarbonate"}
CHART_VARIABLES = {"heart_rate", "sbp", "dbp"}
VALID_RANGES = {
    "creatinine": (0.0, 30.0), "bun": (0.0, 250.0), "sodium": (80.0, 220.0),
    "potassium": (1.0, 15.0), "chloride": (50.0, 170.0), "bicarbonate": (1.0, 80.0),
    "heart_rate": (10.0, 300.0), "sbp": (20.0, 300.0), "dbp": (10.0, 200.0), "urine_output": (0.0, 10000.0),
}


def _index_stays(stays: list[ICUStay]) -> tuple[dict[int, ICUStay], dict[int, ICUStay], dict[int, ICUStay]]:
    by_stay = {stay.stay_id: stay for stay in stays}
    by_hadm: dict[int, ICUStay] = {}
    for stay in stays:
        by_hadm.setdefault(stay.hadm_id, stay)
    by_subject = {stay.subject_id: stay for stay in stays}
    return by_stay, by_hadm, by_subject


def _in_range(stay: ICUStay, timestamp: dt.datetime) -> bool:
    return stay.intime <= timestamp <= stay.outtime


def _event(stay: ICUStay, timestamp: dt.datetime, variable: str, value: float, unit: str, source: dict[str, Any], quality: dict[str, Any]) -> Event:
    return Event(
        i=stay.subject_id,
        u=stay.hadm_id,
        v=stay.stay_id,
        tau=timestamp,
        c=source["clock"],
        a=None,
        m={"variable": variable, "value": value, "unit": unit},
        q=quality,
        p=source,
        sigma="observed" if quality.get("valid", False) else "invalid",
    )


def extract_events(root: Path, stays: list[ICUStay], config: dict[str, Any]) -> tuple[dict[int, list[Event]], dict[str, Any]]:
    by_stay, by_hadm, _ = _index_stays(stays)
    lab_items = {int(value["itemid"]): name for name, value in config["lab_items"].items()}
    chart_items = {int(value["itemid"]): name for name, value in config["chart_items"].items()}
    output_items = {int(option["itemid"]): "urine_output" for options in config["output_items"].values() for option in options}
    histories: dict[int, list[Event]] = defaultdict(list)
    counters: dict[str, Counter[str]] = {name: Counter() for name in ("labevents", "chartevents", "outputevents", "inputevents")}
    units: dict[str, Counter[str]] = {name: Counter() for name in ("labs", "chart", "output")}
    duplicate_keys: Counter[str] = Counter()
    seen: set[tuple[str, str]] = set()

    lab_path = root / "hosp" / "labevents.csv.gz"
    for row in iter_rows(lab_path):
        itemid = int(row["itemid"])
        if itemid not in lab_items:
            continue
        hadm_id = int(row["hadm_id"]) if row.get("hadm_id") else None
        stay = by_hadm.get(hadm_id) if hadm_id is not None else None
        timestamp = parse_time(row.get("charttime"))
        counters["labevents"]["selected_item"] += 1
        if stay is None or timestamp is None or not _in_range(stay, timestamp):
            counters["labevents"]["outside_selected_stay"] += 1
            continue
        value = parse_float(row.get("valuenum"))
        if value is None:
            counters["labevents"]["missing_or_non_numeric"] += 1
            continue
        unit = row.get("valueuom", "")
        units["labs"][f"{lab_items[itemid]}|{unit}"] += 1
        key = ("lab", row.get("labevent_id", ""))
        if key in seen:
            duplicate_keys["labevents"] += 1
        seen.add(key)
        low, high = VALID_RANGES[lab_items[itemid]]
        histories[stay.stay_id].append(_event(stay, timestamp, lab_items[itemid], value, unit, {"table": "hosp/labevents", "row_id": row.get("labevent_id"), "itemid": itemid, "clock": "charttime", "storetime": row.get("storetime")}, {"valid": low <= value <= high, "flag": row.get("flag", ""), "priority": row.get("priority", "")}))

    chart_path = root / "icu" / "chartevents.csv.gz"
    for row in iter_rows(chart_path):
        itemid = int(row["itemid"])
        if itemid not in chart_items:
            continue
        stay_id = int(row["stay_id"]) if row.get("stay_id") else None
        stay = by_stay.get(stay_id) if stay_id is not None else None
        timestamp = parse_time(row.get("charttime"))
        counters["chartevents"]["selected_item"] += 1
        if stay is None or timestamp is None or not _in_range(stay, timestamp):
            counters["chartevents"]["outside_selected_stay"] += 1
            continue
        value = parse_float(row.get("valuenum"))
        if value is None:
            counters["chartevents"]["missing_or_non_numeric"] += 1
            continue
        unit = row.get("valueuom", "")
        units["chart"][f"{chart_items[itemid]}|{unit}"] += 1
        key = ("chart", row.get("stay_id", "") + ":" + row.get("charttime", "") + ":" + row.get("itemid", ""))
        duplicate_keys["chartevents"] += int(key in seen)
        seen.add(key)
        variable = chart_items[itemid]
        low, high = VALID_RANGES[variable]
        histories[stay.stay_id].append(_event(stay, timestamp, variable, value, unit, {"table": "icu/chartevents", "row_id": row.get("stay_id") + ":" + row.get("charttime", "") + ":" + row.get("itemid", ""), "itemid": itemid, "clock": "charttime", "storetime": row.get("storetime")}, {"valid": low <= value <= high, "warning": row.get("warning", "")}))

    output_path = root / "icu" / "outputevents.csv.gz"
    for row in iter_rows(output_path):
        itemid = int(row["itemid"])
        if itemid not in output_items:
            continue
        stay_id = int(row["stay_id"]) if row.get("stay_id") else None
        stay = by_stay.get(stay_id) if stay_id is not None else None
        timestamp = parse_time(row.get("charttime"))
        counters["outputevents"]["selected_item"] += 1
        if stay is None or timestamp is None or not _in_range(stay, timestamp):
            counters["outputevents"]["outside_selected_stay"] += 1
            continue
        value = parse_float(row.get("value"))
        if value is None:
            counters["outputevents"]["missing_or_non_numeric"] += 1
            continue
        unit = row.get("valueuom", "")
        units["output"][f"urine_output|{unit}"] += 1
        low, high = VALID_RANGES["urine_output"]
        histories[stay.stay_id].append(_event(stay, timestamp, "urine_output", value, unit, {"table": "icu/outputevents", "row_id": row.get("stay_id") + ":" + row.get("charttime", "") + ":" + row.get("itemid", ""), "itemid": itemid, "clock": "charttime", "storetime": row.get("storetime")}, {"valid": low <= value <= high}))

    input_path = root / "icu" / "inputevents.csv.gz"
    for row in iter_rows(input_path):
        if row.get("stay_id") and int(row["stay_id"]) in by_stay:
            counters["inputevents"]["selected_stay"] += 1
            if row.get("amountuom"):
                units.setdefault("input", Counter())[row["amountuom"]] += 1

    for stay_id in histories:
        histories[stay_id].sort(key=lambda event: event.tau)
    report = {
        "event_counts": {name: dict(counts) for name, counts in counters.items()},
        "units": {name: dict(counts) for name, counts in units.items()},
        "duplicate_keys": dict(duplicate_keys),
        "history_count": len(histories),
        "events_by_stay": {str(stay_id): len(events) for stay_id, events in histories.items()},
    }
    return dict(histories), report
