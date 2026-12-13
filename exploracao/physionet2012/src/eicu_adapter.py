"""Adaptador do eICU-CRD para o contrato comum da validação POM."""

from __future__ import annotations

import csv
import gzip
import random
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, Iterator

from .loader import ChallengeRecord, Observation


URINE_LABELS = {
    "urine",
    "urine catheter",
    "urine output-foley",
    "urine output-foley",
    "sn urine output(ml)",
    "urine, void:",
    "urine output (ml)-urethral catheter",
}


def _rows(path: Path) -> Iterator[dict[str, str]]:
    with gzip.open(path, "rt", encoding="utf-8", newline="") as handle:
        yield from csv.DictReader(handle)


def _number(value: str | None) -> float | None:
    if value in (None, ""):
        return None
    try:
        number = float(value)
    except ValueError:
        return None
    if number != number or number in (float("inf"), float("-inf")):
        return None
    return number


def _integer(value: str | None) -> int | None:
    number = _number(value)
    return None if number is None else int(number)


def _temperature(value: float) -> float | None:
    """Normaliza a mistura documentada de Celsius e Fahrenheit do Demo."""
    if 70.0 <= value <= 115.0:
        value = (value - 32.0) * 5.0 / 9.0
    return value if 25.0 <= value <= 45.0 else None


def _bounded(value: float | None, low: float, high: float) -> float | None:
    return value if value is not None and low <= value <= high else None


def load_eicu_records(
    root: str | Path,
    input_hours: float = 24.0,
    record_limit: int | None = None,
    selection_seed: int = 20261210,
) -> tuple[list[ChallengeRecord], dict[str, Any]]:
    """Seleciona a primeira estada elegível por internação hospitalar.

    Tempos do eICU são offsets, em minutos, relativos à entrada na unidade. A
    janela é semiaberta, ``0 <= offset < input_hours * 60``. O alvo binário é
    ``hospitaldischargestatus == 'Expired'``.
    """
    root = Path(root)
    required = tuple(root / name for name in (
        "patient.csv.gz",
        "lab.csv.gz",
        "vitalPeriodic.csv.gz",
        "vitalAperiodic.csv.gz",
        "intakeOutput.csv.gz",
    ))
    missing = [str(path) for path in required if not path.exists()]
    if missing:
        raise FileNotFoundError(f"tabelas eICU ausentes: {missing}")

    limit = int(round(input_hours * 60))
    candidates: list[dict[str, Any]] = []
    rejected = Counter()
    for row in _rows(root / "patient.csv.gz"):
        stay_id = _integer(row.get("patientunitstayid"))
        health_stay_id = _integer(row.get("patienthealthsystemstayid"))
        discharge_offset = _integer(row.get("unitdischargeoffset"))
        visit_number = _integer(row.get("unitvisitnumber"))
        status = row.get("hospitaldischargestatus", "").strip()
        if stay_id is None or health_stay_id is None or visit_number is None:
            rejected["invalid_identifier"] += 1
            continue
        if status not in {"Alive", "Expired"}:
            rejected["missing_binary_outcome"] += 1
            continue
        if discharge_offset is None or discharge_offset < limit:
            rejected["shorter_than_input_window"] += 1
            continue
        candidates.append({
            "stay_id": stay_id,
            "health_stay_id": health_stay_id,
            "unique_patient": row.get("uniquepid", ""),
            "hospital_id": _integer(row.get("hospitalid")),
            "visit_number": visit_number,
            "outcome": int(status == "Expired"),
        })

    first_by_admission: dict[int, dict[str, Any]] = {}
    for stay in sorted(candidates, key=lambda value: (value["health_stay_id"], value["visit_number"], value["stay_id"])):
        first_by_admission.setdefault(stay["health_stay_id"], stay)
    selected = sorted(first_by_admission.values(), key=lambda value: value["stay_id"])
    selected_before_limit = len(selected)
    if record_limit is not None:
        if record_limit <= 0:
            raise ValueError("record_limit deve ser positivo")
        if len(selected) > record_limit:
            selected = sorted(
                random.Random(selection_seed).sample(selected, record_limit),
                key=lambda value: value["stay_id"],
            )
    selected_ids = {stay["stay_id"] for stay in selected}
    observations: dict[int, list[Observation]] = defaultdict(list)
    event_counts = Counter()

    def add(stay_id: int, offset: int | None, parameter: str, value: float | None) -> None:
        if stay_id not in selected_ids or offset is None or not 0 <= offset < limit or value is None:
            return
        observations[stay_id].append(Observation(offset, parameter, value))
        event_counts[parameter] += 1

    for row in _rows(root / "lab.csv.gz"):
        stay_id = _integer(row.get("patientunitstayid"))
        if stay_id not in selected_ids:
            continue
        name = row.get("labname", "").strip().lower()
        offset = _integer(row.get("labresultoffset"))
        value = _number(row.get("labresult"))
        if name == "creatinine":
            add(stay_id, offset, "Creatinine", _bounded(value, 0.0, 30.0))
        elif name == "bun":
            add(stay_id, offset, "BUN", _bounded(value, 0.0, 250.0))

    for row in _rows(root / "vitalPeriodic.csv.gz"):
        stay_id = _integer(row.get("patientunitstayid"))
        if stay_id not in selected_ids:
            continue
        offset = _integer(row.get("observationoffset"))
        add(stay_id, offset, "HR", _bounded(_number(row.get("heartrate")), 10.0, 300.0))
        add(stay_id, offset, "RespRate", _bounded(_number(row.get("respiration")), 1.0, 200.0))
        raw_temperature = _number(row.get("temperature"))
        add(stay_id, offset, "Temp", _temperature(raw_temperature) if raw_temperature is not None else None)

    for row in _rows(root / "vitalAperiodic.csv.gz"):
        stay_id = _integer(row.get("patientunitstayid"))
        if stay_id not in selected_ids:
            continue
        offset = _integer(row.get("observationoffset"))
        add(stay_id, offset, "NISysABP", _bounded(_number(row.get("noninvasivesystolic")), 20.0, 300.0))

    for row in _rows(root / "intakeOutput.csv.gz"):
        stay_id = _integer(row.get("patientunitstayid"))
        if stay_id not in selected_ids:
            continue
        label = row.get("celllabel", "").strip().lower()
        if label not in URINE_LABELS:
            continue
        offset = _integer(row.get("intakeoutputoffset"))
        value = _bounded(_number(row.get("cellvaluenumeric")), 0.0, 10000.0)
        add(stay_id, offset, "Urine", value)

    records: list[ChallengeRecord] = []
    no_observations = 0
    for stay in selected:
        events = tuple(sorted(observations.get(stay["stay_id"], []), key=lambda value: value.minutes))
        if not events:
            no_observations += 1
            continue
        records.append(ChallengeRecord(
            record_id=stay["stay_id"],
            observations=events,
            outcome=stay["outcome"],
            site_id=stay["hospital_id"],
        ))

    report = {
        "input_window_hours": input_hours,
        "candidate_stays": len(candidates),
        "selected_first_stays_before_limit": selected_before_limit,
        "selected_first_stays_per_hospital_admission": len(selected),
        "records_with_observations": len(records),
        "selected_without_observations": no_observations,
        "outcome_counts": dict(Counter(record.outcome for record in records)),
        "event_counts": dict(event_counts),
        "hospital_count": len({stay["hospital_id"] for stay in selected if stay["hospital_id"] is not None}),
        "unique_patient_count": len({stay["unique_patient"] for stay in selected if stay["unique_patient"]}),
        "rejected_stays": dict(rejected),
        "selection_rule": "first eligible unit stay per patienthealthsystemstayid",
        "record_limit": record_limit,
        "selection_seed": selection_seed if record_limit is not None else None,
        "outcome": "patient.hospitaldischargestatus == Expired",
        "window": "0 <= event offset < input_hours * 60",
        "temperature_conversion": "70–115 interpreted as Fahrenheit; 25–45 as Celsius; other values excluded",
        "urine_labels": sorted(URINE_LABELS),
    }
    return records, report
