"""Construção auditável da coorte de primeira internação em UTI."""

from __future__ import annotations

import datetime as dt
from dataclasses import dataclass, asdict
from pathlib import Path
from typing import Any

from .io import parse_float, read_rows


def parse_time(value: str | None) -> dt.datetime | None:
    if not value:
        return None
    return dt.datetime.fromisoformat(value)


@dataclass(frozen=True)
class ICUStay:
    subject_id: int
    hadm_id: int
    stay_id: int
    intime: dt.datetime
    outtime: dt.datetime
    los_hours: float
    first_careunit: str
    last_careunit: str
    anchor_age: int | None
    gender: str | None

    def as_record(self) -> dict[str, Any]:
        record = asdict(self)
        record["intime"] = self.intime.isoformat(sep=" ")
        record["outtime"] = self.outtime.isoformat(sep=" ")
        return record


def _read_core(root: Path) -> tuple[dict[int, dict[str, str]], dict[tuple[int, int], dict[str, str]], list[dict[str, str]]]:
    patients = {int(row["subject_id"]): row for row in read_rows(root / "hosp" / "patients.csv.gz")}
    admissions = {(int(row["subject_id"]), int(row["hadm_id"])): row for row in read_rows(root / "hosp" / "admissions.csv.gz")}
    stays = read_rows(root / "icu" / "icustays.csv.gz")
    return patients, admissions, stays


def build_first_icu_cohort(root: Path, require_hours: float = 6.0) -> tuple[list[ICUStay], dict[str, Any]]:
    patients, admissions, stay_rows = _read_core(root)
    candidates: list[ICUStay] = []
    rejected = {"missing_patient": 0, "missing_admission": 0, "invalid_time": 0, "shorter_than_input": 0}
    for row in stay_rows:
        subject_id, hadm_id, stay_id = int(row["subject_id"]), int(row["hadm_id"]), int(row["stay_id"])
        patient = patients.get(subject_id)
        admission = admissions.get((subject_id, hadm_id))
        intime, outtime = parse_time(row.get("intime")), parse_time(row.get("outtime"))
        if patient is None:
            rejected["missing_patient"] += 1
            continue
        if admission is None:
            rejected["missing_admission"] += 1
            continue
        if intime is None or outtime is None or outtime <= intime:
            rejected["invalid_time"] += 1
            continue
        los_hours = (outtime - intime).total_seconds() / 3600.0
        if los_hours < require_hours:
            rejected["shorter_than_input"] += 1
            continue
        candidates.append(ICUStay(subject_id, hadm_id, stay_id, intime, outtime, los_hours, row["first_careunit"], row["last_careunit"], int(patient["anchor_age"]) if patient.get("anchor_age") else None, patient.get("gender")))

    first_by_subject: dict[int, ICUStay] = {}
    for stay in sorted(candidates, key=lambda value: (value.subject_id, value.intime, value.stay_id)):
        first_by_subject.setdefault(stay.subject_id, stay)
    selected = sorted(first_by_subject.values(), key=lambda value: value.subject_id)
    report = {
        "patients": len(patients),
        "admissions": len(admissions),
        "icu_stay_rows": len(stay_rows),
        "candidate_stays_after_integrity": len(candidates),
        "selected_first_stays": len(selected),
        "subjects_with_multiple_eligible_stays": sum(1 for subject in {s.subject_id for s in candidates} if sum(s2.subject_id == subject for s2 in candidates) > 1),
        "rejected": rejected,
        "require_hours": require_hours,
        "selection_rule": "first eligible ICU stay per subject by intime",
        "stays": [stay.as_record() for stay in selected],
    }
    return selected, report
