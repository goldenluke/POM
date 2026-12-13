"""Adaptador auditável do MIMIC-IV para o contrato finito da validação POM.

O adaptador não estima uma lei clínica. Ele seleciona a primeira estada de UTI de
cada paciente com duração suficiente, converte eventos estruturados em observações
relativas à admissão na UTI e usa ``hospital_expire_flag`` como alvo binário.
"""

from __future__ import annotations

import csv
import gzip
import random
from collections import Counter, defaultdict
from datetime import datetime
from pathlib import Path
from typing import Any, Callable, Iterator

from .loader import ChallengeRecord, Observation


LAB_ITEMS = {
    50912: "Creatinine",
    51006: "BUN",
}


def _identity(value: float) -> float:
    return value


def _fahrenheit_to_celsius(value: float) -> float:
    return (value - 32.0) * 5.0 / 9.0


CHART_ITEMS: dict[int, tuple[str, Callable[[float], float]]] = {
    220045: ("HR", _identity),
    220179: ("NISysABP", _identity),
    220210: ("RespRate", _identity),
    223761: ("Temp", _fahrenheit_to_celsius),
    223762: ("Temp", _identity),
}

OUTPUT_ITEMS = {226559, 226560, 226566, 227489}


def _rows(path: Path) -> Iterator[dict[str, str]]:
    with gzip.open(path, "rt", encoding="utf-8", newline="") as handle:
        yield from csv.DictReader(handle)


def _time(value: str | None) -> datetime | None:
    if not value:
        return None
    return datetime.fromisoformat(value)


def _number(value: str | None) -> float | None:
    if value in (None, ""):
        return None
    try:
        number = float(value)
    except ValueError:
        return None
    if number != number or number in (float("inf"), float("-inf")) or number < 0:
        return None
    return number


def _minutes(start: datetime, timestamp: datetime) -> int:
    return int((timestamp - start).total_seconds() // 60)


def load_mimic_iv_records(
    root: str | Path,
    input_hours: float = 24.0,
    record_limit: int | None = None,
    selection_seed: int = 20261210,
) -> tuple[list[ChallengeRecord], dict[str, Any]]:
    """Converte tabelas MIMIC-IV em registros usados pelo pipeline comum.

    A janela é semiaberta, ``intime <= charttime < intime + input_hours``. A
    seleção da primeira estada é feita antes da extração de eventos e não depende
    do desfecho. O mesmo código funciona no Demo e no conjunto completo quando as
    tabelas estruturadas possuem o esquema oficial correspondente.
    """
    root = Path(root)
    required = (
        root / "hosp" / "admissions.csv.gz",
        root / "hosp" / "labevents.csv.gz",
        root / "icu" / "icustays.csv.gz",
        root / "icu" / "chartevents.csv.gz",
        root / "icu" / "outputevents.csv.gz",
    )
    missing = [str(path) for path in required if not path.exists()]
    if missing:
        raise FileNotFoundError(f"tabelas MIMIC-IV ausentes: {missing}")

    admissions = {
        int(row["hadm_id"]): row
        for row in _rows(root / "hosp" / "admissions.csv.gz")
        if row.get("hadm_id") and row.get("hospital_expire_flag") in {"0", "1"}
    }
    candidates: list[dict[str, Any]] = []
    rejected = Counter()
    for row in _rows(root / "icu" / "icustays.csv.gz"):
        try:
            subject_id = int(row["subject_id"])
            hadm_id = int(row["hadm_id"])
            stay_id = int(row["stay_id"])
        except (KeyError, TypeError, ValueError):
            rejected["invalid_identifier"] += 1
            continue
        intime, outtime = _time(row.get("intime")), _time(row.get("outtime"))
        if hadm_id not in admissions:
            rejected["missing_binary_outcome"] += 1
            continue
        if intime is None or outtime is None or outtime <= intime:
            rejected["invalid_stay_time"] += 1
            continue
        duration_hours = (outtime - intime).total_seconds() / 3600.0
        if duration_hours < input_hours:
            rejected["shorter_than_input_window"] += 1
            continue
        candidates.append({
            "subject_id": subject_id,
            "hadm_id": hadm_id,
            "stay_id": stay_id,
            "intime": intime,
            "outtime": outtime,
            "duration_hours": duration_hours,
        })

    selected: dict[int, dict[str, Any]] = {}
    for stay in sorted(candidates, key=lambda value: (value["subject_id"], value["intime"], value["stay_id"])):
        selected.setdefault(stay["subject_id"], stay)
    selected_stays = sorted(selected.values(), key=lambda value: value["stay_id"])
    selected_before_limit = len(selected_stays)
    if record_limit is not None:
        if record_limit <= 0:
            raise ValueError("record_limit deve ser positivo")
        if len(selected_stays) > record_limit:
            selected_stays = sorted(
                random.Random(selection_seed).sample(selected_stays, record_limit),
                key=lambda value: value["stay_id"],
            )
    by_stay = {stay["stay_id"]: stay for stay in selected_stays}
    by_hadm = {stay["hadm_id"]: stay for stay in selected_stays}
    observations: dict[int, list[Observation]] = defaultdict(list)
    event_counts = Counter()

    def inside(stay: dict[str, Any], timestamp: datetime) -> bool:
        minutes = _minutes(stay["intime"], timestamp)
        return 0 <= minutes < int(round(60 * input_hours))

    for row in _rows(root / "hosp" / "labevents.csv.gz"):
        try:
            itemid = int(row["itemid"])
            hadm_id = int(row["hadm_id"])
        except (KeyError, TypeError, ValueError):
            continue
        if itemid not in LAB_ITEMS or hadm_id not in by_hadm:
            continue
        stay = by_hadm[hadm_id]
        timestamp, value = _time(row.get("charttime")), _number(row.get("valuenum"))
        if timestamp is None or value is None or not inside(stay, timestamp):
            event_counts["lab_rejected"] += 1
            continue
        observations[stay["stay_id"]].append(
            Observation(_minutes(stay["intime"], timestamp), LAB_ITEMS[itemid], value)
        )
        event_counts[LAB_ITEMS[itemid]] += 1

    for row in _rows(root / "icu" / "chartevents.csv.gz"):
        try:
            itemid = int(row["itemid"])
            stay_id = int(row["stay_id"])
        except (KeyError, TypeError, ValueError):
            continue
        if itemid not in CHART_ITEMS or stay_id not in by_stay:
            continue
        stay = by_stay[stay_id]
        timestamp, value = _time(row.get("charttime")), _number(row.get("valuenum"))
        if timestamp is None or value is None or not inside(stay, timestamp):
            event_counts["chart_rejected"] += 1
            continue
        parameter, transform = CHART_ITEMS[itemid]
        observations[stay_id].append(
            Observation(_minutes(stay["intime"], timestamp), parameter, transform(value))
        )
        event_counts[parameter] += 1

    for row in _rows(root / "icu" / "outputevents.csv.gz"):
        try:
            itemid = int(row["itemid"])
            stay_id = int(row["stay_id"])
        except (KeyError, TypeError, ValueError):
            continue
        if itemid not in OUTPUT_ITEMS or stay_id not in by_stay:
            continue
        stay = by_stay[stay_id]
        timestamp, value = _time(row.get("charttime")), _number(row.get("value"))
        if timestamp is None or value is None or not inside(stay, timestamp):
            event_counts["output_rejected"] += 1
            continue
        observations[stay_id].append(
            Observation(_minutes(stay["intime"], timestamp), "Urine", value)
        )
        event_counts["Urine"] += 1

    records: list[ChallengeRecord] = []
    no_observations = 0
    for stay in selected_stays:
        stay_observations = tuple(sorted(observations.get(stay["stay_id"], []), key=lambda value: value.minutes))
        if not stay_observations:
            no_observations += 1
            continue
        admission = admissions[stay["hadm_id"]]
        records.append(ChallengeRecord(
            record_id=stay["stay_id"],
            observations=stay_observations,
            outcome=int(admission["hospital_expire_flag"]),
            site_id="BIDMC",
        ))

    report = {
        "input_window_hours": input_hours,
        "admissions_with_binary_outcome": len(admissions),
        "candidate_stays": len(candidates),
        "selected_first_stays_before_limit": selected_before_limit,
        "selected_first_stays": len(selected_stays),
        "records_with_observations": len(records),
        "selected_without_observations": no_observations,
        "outcome_counts": dict(Counter(record.outcome for record in records)),
        "event_counts": dict(event_counts),
        "rejected_stays": dict(rejected),
        "selection_rule": "first ICU stay per subject with duration >= input window",
        "record_limit": record_limit,
        "selection_seed": selection_seed if record_limit is not None else None,
        "outcome": "hosp/admissions.hospital_expire_flag",
        "window": "intime <= charttime < intime + input_hours",
        "item_maps": {
            "labs": LAB_ITEMS,
            "charts": {itemid: parameter for itemid, (parameter, _) in CHART_ITEMS.items()},
            "urine_output": sorted(OUTPUT_ITEMS),
        },
        "temperature_conversion": "itemid 223761: (F - 32) * 5/9; itemid 223762: Celsius unchanged",
    }
    return records, report
