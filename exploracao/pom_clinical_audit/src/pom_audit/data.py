"""Extração reproduzível dos demos MIMIC-IV e eICU-CRD.

O alvo é calculado antes de qualquer compressão. Os adaptadores mantêm contratos
temporais distintos: MIMIC usa ``charttime`` e um corte estrito por ``storetime``;
o demo eICU fornece ``observationoffset``, mas não um relógio de disponibilidade.
"""

from __future__ import annotations

import csv
import gzip
from collections import Counter, defaultdict
from dataclasses import dataclass
from datetime import datetime, timedelta
from fractions import Fraction as F
from pathlib import Path
from typing import Iterable


WINDOW_SECONDS = 24 * 60 * 60
BIN_SECONDS = 6 * 60 * 60


@dataclass(frozen=True, order=True)
class Measurement:
    """Uma observação válida de PAM não invasiva na janela."""

    second: int
    order: int
    value: F


@dataclass(frozen=True)
class PatientRecord:
    """Histórico individual já materializado, ainda sem compressão."""

    source: str
    patient_id: str
    stay_id: str
    hospital_id: str | None
    measurements: tuple[Measurement, ...]
    availability_contract: str

    @property
    def target(self) -> F:
        below = sum(measurement.value < 65 for measurement in self.measurements)
        return F(below, len(self.measurements))

    @property
    def bins(self) -> tuple[tuple[Measurement, ...], ...]:
        grouped: list[list[Measurement]] = [[] for _ in range(4)]
        for measurement in self.measurements:
            grouped[min(3, measurement.second // BIN_SECONDS)].append(measurement)
        return tuple(tuple(part) for part in grouped)


@dataclass(frozen=True)
class Cohort:
    source: str
    records: tuple[PatientRecord, ...]
    flow: dict[str, int | str]
    contract: dict[str, str | int | bool]


def _fraction(text: str) -> F:
    return F(text.strip())


def _eligible(measurements: Iterable[Measurement], minimum: int = 8) -> bool:
    values = tuple(measurements)
    return len(values) >= minimum and {value.second // BIN_SECONDS for value in values} == {0, 1, 2, 3}


def _parse_eicu_age(text: str) -> int | None:
    value = text.strip()
    if not value:
        return None
    if value.startswith(">"):
        try:
            return int(value[1:].strip()) + 1
        except ValueError:
            return None
    try:
        return int(float(value))
    except ValueError:
        return None


def load_mimic_demo(
    root: str | Path,
    minimum_measurements: int = 8,
    plausible_min: int = 20,
    plausible_max: int = 200,
    strict_availability: bool = True,
) -> Cohort:
    """Materializa a primeira internação elegível de cada paciente no demo.

    ``strict_availability`` exige ``storetime <= intime + 24h``. A regra não
    afirma que ``storetime`` seja visibilidade clínica real; ela é apenas a proxy
    operacional mais estrita presente no demo.
    """

    base = Path(root)
    patient_file = base / "hosp" / "patients.csv.gz"
    stay_file = base / "icu" / "icustays.csv.gz"
    chart_file = base / "icu" / "chartevents.csv.gz"
    if not all(path.is_file() for path in (patient_file, stay_file, chart_file)):
        raise FileNotFoundError("arquivos obrigatórios do MIMIC-IV Demo não encontrados")

    ages: dict[int, int] = {}
    with gzip.open(patient_file, "rt", newline="") as handle:
        for row in csv.DictReader(handle):
            ages[int(row["subject_id"])] = int(row["anchor_age"])

    stays: list[dict[str, object]] = []
    with gzip.open(stay_file, "rt", newline="") as handle:
        for row in csv.DictReader(handle):
            subject_id = int(row["subject_id"])
            intime = datetime.fromisoformat(row["intime"])
            outtime = datetime.fromisoformat(row["outtime"])
            stays.append(
                {
                    "subject_id": subject_id,
                    "stay_id": int(row["stay_id"]),
                    "intime": intime,
                    "outtime": outtime,
                    "adult": ages.get(subject_id, -1) >= 18,
                }
            )

    candidates = {
        int(stay["stay_id"]): stay
        for stay in stays
        if bool(stay["adult"])
        and stay["outtime"] - stay["intime"] >= timedelta(seconds=WINDOW_SECONDS)  # type: ignore[operator]
    }
    measurements: dict[int, list[Measurement]] = defaultdict(list)
    counters: Counter[str] = Counter()
    with gzip.open(chart_file, "rt", newline="") as handle:
        for order, row in enumerate(csv.DictReader(handle)):
            if row["itemid"] != "220181":
                continue
            counters["nbpm_rows"] += 1
            try:
                stay_id = int(row["stay_id"])
                value = _fraction(row["valuenum"])
            except (ValueError, ZeroDivisionError):
                counters["invalid_numeric_rows"] += 1
                continue
            stay = candidates.get(stay_id)
            if stay is None:
                continue
            charttime = datetime.fromisoformat(row["charttime"])
            intime = stay["intime"]
            assert isinstance(intime, datetime)
            offset = int((charttime - intime).total_seconds())
            if not 0 <= offset < WINDOW_SECONDS:
                continue
            counters["rows_in_reference_window"] += 1
            if strict_availability:
                if not row["storetime"]:
                    counters["rows_without_storetime"] += 1
                    continue
                storetime = datetime.fromisoformat(row["storetime"])
                if storetime > intime + timedelta(seconds=WINDOW_SECONDS):
                    counters["rows_after_availability_cutoff"] += 1
                    continue
            counters["rows_passing_availability"] += 1
            if not F(plausible_min) <= value <= F(plausible_max):
                counters["rows_outside_technical_plausibility"] += 1
                continue
            measurements[stay_id].append(Measurement(offset, order, value))

    by_subject: dict[int, list[dict[str, object]]] = defaultdict(list)
    for stay in candidates.values():
        by_subject[int(stay["subject_id"])].append(stay)
    records: list[PatientRecord] = []
    patients_with_any = 0
    patients_insufficient = 0
    for subject_id, patient_stays in sorted(by_subject.items()):
        selected: tuple[dict[str, object], tuple[Measurement, ...]] | None = None
        any_measurement = False
        for stay in sorted(patient_stays, key=lambda item: (item["intime"], item["stay_id"])):
            values = tuple(sorted(measurements.get(int(stay["stay_id"]), ())))
            any_measurement = any_measurement or bool(values)
            if _eligible(values, minimum_measurements):
                selected = stay, values
                break
        patients_with_any += int(any_measurement)
        if selected is None:
            patients_insufficient += 1
            continue
        stay, values = selected
        records.append(
            PatientRecord(
                source="mimic_iv_demo",
                patient_id=str(subject_id),
                stay_id=str(stay["stay_id"]),
                hospital_id=None,
                measurements=values,
                availability_contract=(
                    "charttime_in_[0,24h)_and_storetime_le_24h"
                    if strict_availability
                    else "charttime_in_[0,24h)_only"
                ),
            )
        )

    flow: dict[str, int | str] = {
        "patient_rows": len(ages),
        "icu_stays": len(stays),
        "adult_stays_at_least_24h": len(candidates),
        "patients_with_candidate_stay": len(by_subject),
        "patients_with_any_valid_window_measurement": patients_with_any,
        "patients_excluded_for_density_or_bin_coverage": patients_insufficient,
        "eligible_patients": len(records),
        **dict(counters),
    }
    contract: dict[str, str | int | bool] = {
        "measurement": "Non Invasive Blood Pressure mean (itemid 220181)",
        "unit": "mmHg",
        "window_hours": 24,
        "bins": 4,
        "minimum_measurements": minimum_measurements,
        "plausible_min": plausible_min,
        "plausible_max": plausible_max,
        "strict_availability": strict_availability,
        "availability_proxy": "storetime",
        "target": "proportion_of_registered_measurements_below_65",
    }
    return Cohort("mimic_iv_demo", tuple(records), flow, contract)


def load_eicu_demo(
    root: str | Path,
    minimum_measurements: int = 8,
    plausible_min: int = 20,
    plausible_max: int = 200,
) -> Cohort:
    """Materializa a primeira internação elegível de cada paciente no demo eICU.

    O arquivo ``vitalAperiodic`` oferece ``observationoffset`` e PAM não invasiva,
    mas não um horário de disponibilidade. Por isso este adaptador não aplica nem
    simula um corte de disponibilidade.
    """

    base = Path(root)
    patient_file = base / "patient.csv.gz"
    vital_file = base / "vitalAperiodic.csv.gz"
    if not patient_file.is_file() or not vital_file.is_file():
        raise FileNotFoundError("arquivos obrigatórios do eICU Demo não encontrados")

    stays: list[dict[str, object]] = []
    with gzip.open(patient_file, "rt", newline="") as handle:
        for row in csv.DictReader(handle):
            age = _parse_eicu_age(row["age"])
            try:
                discharge = int(row["unitdischargeoffset"])
                visit = int(row["unitvisitnumber"] or 10**9)
            except ValueError:
                continue
            stays.append(
                {
                    "patient_id": row["uniquepid"],
                    "stay_id": int(row["patientunitstayid"]),
                    "hospital_id": row["hospitalid"],
                    "visit": visit,
                    "adult": age is not None and age >= 18,
                    "duration": discharge,
                }
            )
    candidates = {
        int(stay["stay_id"]): stay
        for stay in stays
        if bool(stay["adult"]) and int(stay["duration"]) >= 24 * 60
    }
    measurements: dict[int, list[Measurement]] = defaultdict(list)
    counters: Counter[str] = Counter()
    with gzip.open(vital_file, "rt", newline="") as handle:
        for order, row in enumerate(csv.DictReader(handle)):
            if not row["noninvasivemean"]:
                continue
            counters["noninvasive_mean_rows"] += 1
            try:
                stay_id = int(row["patientunitstayid"])
                minute = int(row["observationoffset"])
                value = _fraction(row["noninvasivemean"])
            except (ValueError, ZeroDivisionError):
                counters["invalid_numeric_rows"] += 1
                continue
            if stay_id not in candidates or not 0 <= minute < 24 * 60:
                continue
            counters["rows_in_reference_window"] += 1
            if not F(plausible_min) <= value <= F(plausible_max):
                counters["rows_outside_technical_plausibility"] += 1
                continue
            measurements[stay_id].append(Measurement(minute * 60, order, value))

    by_patient: dict[str, list[dict[str, object]]] = defaultdict(list)
    for stay in candidates.values():
        by_patient[str(stay["patient_id"])].append(stay)
    records: list[PatientRecord] = []
    patients_with_any = 0
    patients_insufficient = 0
    for patient_id, patient_stays in sorted(by_patient.items()):
        selected: tuple[dict[str, object], tuple[Measurement, ...]] | None = None
        any_measurement = False
        for stay in sorted(patient_stays, key=lambda item: (item["visit"], item["stay_id"])):
            values = tuple(sorted(measurements.get(int(stay["stay_id"]), ())))
            any_measurement = any_measurement or bool(values)
            if _eligible(values, minimum_measurements):
                selected = stay, values
                break
        patients_with_any += int(any_measurement)
        if selected is None:
            patients_insufficient += 1
            continue
        stay, values = selected
        records.append(
            PatientRecord(
                source="eicu_demo",
                patient_id=patient_id,
                stay_id=str(stay["stay_id"]),
                hospital_id=str(stay["hospital_id"]),
                measurements=values,
                availability_contract="observationoffset_in_[0,24h)_no_availability_clock",
            )
        )

    flow: dict[str, int | str] = {
        "unit_stays": len(stays),
        "adult_stays_at_least_24h": len(candidates),
        "patients_with_candidate_stay": len(by_patient),
        "patients_with_any_valid_window_measurement": patients_with_any,
        "patients_excluded_for_density_or_bin_coverage": patients_insufficient,
        "eligible_patients": len(records),
        **dict(counters),
    }
    contract: dict[str, str | int | bool] = {
        "measurement": "vitalAperiodic.noninvasivemean",
        "unit": "mmHg",
        "window_hours": 24,
        "bins": 4,
        "minimum_measurements": minimum_measurements,
        "plausible_min": plausible_min,
        "plausible_max": plausible_max,
        "strict_availability": False,
        "availability_proxy": "unavailable_in_demo",
        "target": "proportion_of_registered_measurements_below_65",
    }
    return Cohort("eicu_demo", tuple(records), flow, contract)


def _challenge_minutes(text: str) -> int:
    hour, minute = text.strip().split(":")
    return 60 * int(hour) + int(minute)


def load_challenge_2012_set(
    root: str | Path,
    minimum_measurements: int = 8,
    plausible_min: int = 20,
    plausible_max: int = 200,
) -> Cohort:
    """Carrega NIMAP das primeiras 24 horas de um conjunto do Challenge 2012.

    Cada arquivo corresponde a uma internação, mas o conjunto não fornece uma
    identidade longitudinal entre internações nem relógio de disponibilidade.
    Por isso a unidade é o registro, e o contrato é retrospectivo.
    """

    base = Path(root)
    paths = sorted(path for path in base.glob("*.txt") if path.stem.isdigit())
    if not paths:
        raise FileNotFoundError(f"nenhum registro do Challenge 2012 em {base}")
    records: list[PatientRecord] = []
    counters: Counter[str] = Counter()
    for path in paths:
        age: F | None = None
        values: list[Measurement] = []
        with path.open("r", encoding="utf-8", newline="") as handle:
            reader = csv.DictReader(handle)
            if reader.fieldnames != ["Time", "Parameter", "Value"]:
                raise ValueError(f"cabeçalho inesperado em {path}")
            for order, row in enumerate(reader):
                parameter = row["Parameter"].strip()
                if parameter == "Age" and row["Value"].strip() != "-1":
                    age = _fraction(row["Value"])
                    continue
                if parameter != "NIMAP" or row["Value"].strip() == "-1":
                    continue
                counters["nimap_rows"] += 1
                try:
                    minute = _challenge_minutes(row["Time"])
                    value = _fraction(row["Value"])
                except (ValueError, ZeroDivisionError):
                    counters["invalid_numeric_rows"] += 1
                    continue
                if not 0 <= minute < 24 * 60:
                    continue
                counters["rows_in_reference_window"] += 1
                if not F(plausible_min) <= value <= F(plausible_max):
                    counters["rows_outside_technical_plausibility"] += 1
                    continue
                values.append(Measurement(minute * 60, order, value))
        if age is None or age < 18:
            counters["records_excluded_age"] += 1
            continue
        ordered = tuple(sorted(values))
        if not _eligible(ordered, minimum_measurements):
            counters["records_excluded_density_or_bins"] += 1
            continue
        records.append(
            PatientRecord(
                source=f"challenge_2012_{base.name}",
                patient_id=path.stem,
                stay_id=path.stem,
                hospital_id=None,
                measurements=ordered,
                availability_contract="record_time_in_[0,24h)_no_availability_clock",
            )
        )
    flow: dict[str, int | str] = {
        "record_files": len(paths),
        "eligible_records": len(records),
        **dict(counters),
    }
    contract: dict[str, str | int | bool] = {
        "measurement": "NIMAP",
        "unit": "mmHg",
        "window_hours": 24,
        "bins": 4,
        "minimum_measurements": minimum_measurements,
        "plausible_min": plausible_min,
        "plausible_max": plausible_max,
        "strict_availability": False,
        "availability_proxy": "unavailable",
        "target": "proportion_of_registered_measurements_below_65",
        "identity_unit": "record_not_longitudinal_patient",
    }
    return Cohort(f"challenge_2012_{base.name}", tuple(records), flow, contract)
