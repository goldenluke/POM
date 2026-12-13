"""Leitura estrita do formato do PhysioNet/CinC Challenge 2012."""

from __future__ import annotations

import csv
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Observation:
    minutes: float
    parameter: str
    value: float


@dataclass(frozen=True)
class ChallengeRecord:
    record_id: int
    observations: tuple[Observation, ...]
    outcome: int
    saps: int | None = None
    sofa: int | None = None
    length_of_stay: float | None = None
    survival: float | None = None
    site_id: int | str | None = None
    window_alignment: str = "leading"


def _number(value: str) -> float | None:
    value = value.strip()
    if not value:
        return None
    number = float(value)
    return None if number == -1 else number


def _minutes(value: str) -> int:
    parts = value.strip().split(":")
    if len(parts) != 2:
        raise ValueError(f"tempo inválido: {value!r}")
    hours, minutes = int(parts[0]), int(parts[1])
    if hours < 0 or not 0 <= minutes < 60:
        raise ValueError(f"tempo inválido: {value!r}")
    return 60 * hours + minutes


def parse_record(path: str | Path, outcome_row: dict[str, str]) -> ChallengeRecord:
    """Lê um registro, descartando apenas valores ausentes (-1)."""
    with Path(path).open(encoding="utf-8", newline="") as handle:
        rows = list(csv.reader(handle))
    if not rows or rows[0][:3] != ["Time", "Parameter", "Value"]:
        raise ValueError(f"cabeçalho inesperado em {path}")
    record_id: int | None = None
    observations: list[Observation] = []
    for row in rows[1:]:
        if len(row) != 3:
            raise ValueError(f"linha com três campos esperados em {path}: {row!r}")
        minutes = _minutes(row[0])
        parameter = row[1].strip()
        number = _number(row[2])
        if parameter == "RecordID":
            if number is not None:
                record_id = int(number)
            continue
        if number is not None:
            observations.append(Observation(minutes, parameter, number))
    if record_id is None:
        raise ValueError(f"RecordID ausente em {path}")
    outcome_id = int(outcome_row["RecordID"])
    if outcome_id != record_id:
        raise ValueError(f"desfecho não corresponde ao registro {record_id}")
    return ChallengeRecord(
        record_id=record_id,
        observations=tuple(observations),
        outcome=int(outcome_row["In-hospital_death"]),
        saps=_optional_int(outcome_row.get("SAPS-I")),
        sofa=_optional_int(outcome_row.get("SOFA")),
        length_of_stay=_optional_float(outcome_row.get("Length_of_stay")),
        survival=_optional_float(outcome_row.get("Survival")),
    )


def _optional_int(value: str | None) -> int | None:
    number = _optional_float(value)
    return None if number is None else int(number)


def _optional_float(value: str | None) -> float | None:
    if value is None or value.strip() in {"", "-1"}:
        return None
    return float(value)


def read_outcomes(path: str | Path) -> dict[int, dict[str, str]]:
    with Path(path).open(encoding="utf-8", newline="") as handle:
        reader = csv.DictReader(handle)
        if not reader.fieldnames or "RecordID" not in reader.fieldnames:
            raise ValueError("arquivo de desfechos sem coluna RecordID")
        rows = {}
        for row in reader:
            normalized = {str(key).strip(): str(value).strip() for key, value in row.items() if key is not None}
            rows[int(normalized["RecordID"])] = normalized
    return rows


def load_training_set(data_root: str | Path, outcomes_path: str | Path) -> list[ChallengeRecord]:
    """Carrega somente registros que possuem desfecho observável no arquivo informado."""
    root = Path(data_root)
    outcomes = read_outcomes(outcomes_path)
    paths = sorted(path for path in root.glob("*.txt") if path.stem.isdigit())
    if not paths:
        raise FileNotFoundError(f"nenhum registro .txt encontrado em {root}")
    records = []
    for path in paths:
        record_id = int(path.stem)
        if record_id in outcomes:
            records.append(parse_record(path, outcomes[record_id]))
    if not records:
        raise ValueError("nenhum registro do diretório possui linha correspondente em Outcomes-a.txt")
    return sorted(records, key=lambda record: record.record_id)
