"""Adaptador prospectivo do PhysioNet/Computing in Cardiology Challenge 2019.

O adaptador usa as primeiras ``input_hours`` horas como representação e deriva
um alvo binário estritamente posterior ao marco. Registros cujo ``SepsisLabel``
já é positivo na janela de entrada são excluídos. Assim, nenhuma linha usada no
kernel contém o próprio rótulo-alvo ou medições posteriores ao marco.
"""

from __future__ import annotations

import csv
import random
from collections import Counter
from pathlib import Path
from typing import Any

from .loader import ChallengeRecord, Observation


SOURCE_MAP = {
    "HR": "HR",
    "SBP": "NISysABP",
    "Resp": "RespRate",
    "Temp": "Temp",
    "Creatinine": "Creatinine",
    "BUN": "BUN",
}

BOUNDS = {
    "HR": (10.0, 300.0),
    "SBP": (20.0, 300.0),
    "Resp": (1.0, 200.0),
    "Temp": (25.0, 45.0),
    "Creatinine": (0.0, 30.0),
    "BUN": (0.0, 250.0),
}

EXPECTED_COLUMNS = frozenset({*SOURCE_MAP, "ICULOS", "SepsisLabel"})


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


def _rows(path: Path) -> list[dict[str, str]]:
    with path.open(encoding="utf-8", newline="") as handle:
        reader = csv.DictReader(handle, delimiter="|")
        fields = set(reader.fieldnames or ())
        missing = EXPECTED_COLUMNS - fields
        if missing:
            raise ValueError(f"colunas ausentes em {path}: {sorted(missing)}")
        return list(reader)


def _record_id(path: Path) -> int:
    stem = path.stem
    digits = stem[1:] if stem.lower().startswith("p") else stem
    if not digits.isdigit():
        raise ValueError(f"identificador inesperado: {path.name}")
    return int(digits)


def _minutes(row: dict[str, str], path: Path) -> int:
    """Converte ICULOS (1 na primeira hora) em offset iniciado em zero."""
    value = _number(row.get("ICULOS"))
    if value is None or value < 1 or not value.is_integer():
        raise ValueError(f"ICULOS inválido em {path}: {row.get('ICULOS')!r}")
    return 60 * (int(value) - 1)


def _set_name(root: Path, explicit: str | None) -> str:
    if explicit:
        return explicit
    lowered = root.name.lower()
    if lowered.endswith("seta"):
        return "A"
    if lowered.endswith("setb"):
        return "B"
    return root.name


def _label(value: str | None, path: Path) -> int:
    number = _number(value)
    if number not in (0.0, 1.0):
        raise ValueError(f"SepsisLabel não binário em {path}: {value!r}")
    return int(number)


def load_physionet2019_records(
    root: str | Path,
    input_hours: float = 24.0,
    record_limit: int | None = None,
    selection_seed: int = 20261210,
    set_name: str | None = None,
) -> tuple[list[ChallengeRecord], dict[str, Any]]:
    """Converte um conjunto A/B em registros com alvo prospectivo de sepse.

    ``ICULOS=1`` representa o primeiro intervalo horário e é convertido para
    offset zero. A janela é semiaberta: ``0 <= hora < input_hours``. O alvo vale um se há
    ``SepsisLabel == 1`` em alguma linha com ``hora >= input_hours``. Registros
    positivos antes do marco e registros sem seguimento após ele são excluídos.
    Uma eventual limitação amostral é uniforme entre todos os elegíveis e não
    consulta o valor do alvo futuro.
    """
    root = Path(root)
    if input_hours <= 0:
        raise ValueError("input_hours deve ser positivo")
    paths = sorted(root.glob("*.psv"))
    if not paths:
        raise FileNotFoundError(f"nenhum registro .psv encontrado em {root}")

    cutoff_minutes = int(round(60 * input_hours))
    rejected = Counter()
    eligible: list[tuple[Path, int]] = []
    for path in paths:
        rows = _rows(path)
        timeline = [(_minutes(row, path), _label(row.get("SepsisLabel"), path)) for row in rows]
        if any(right <= left for (left, _), (right, _) in zip(timeline, timeline[1:])):
            raise ValueError(f"ICULOS não é estritamente crescente em {path}")
        has_followup = any(minutes >= cutoff_minutes for minutes, _ in timeline)
        if not has_followup:
            rejected["no_followup_after_landmark"] += 1
            continue
        if any(label == 1 and minutes < cutoff_minutes for minutes, label in timeline):
            rejected["positive_label_in_input_window"] += 1
            continue
        future_outcome = int(any(
            label == 1 and minutes >= cutoff_minutes
            for minutes, label in timeline
        ))
        eligible.append((path, future_outcome))

    eligible_before_limit = len(eligible)
    outcome_before_limit = dict(Counter(outcome for _, outcome in eligible))
    if record_limit is not None:
        if record_limit <= 0:
            raise ValueError("record_limit deve ser positivo")
        if len(eligible) > record_limit:
            eligible = sorted(
                random.Random(selection_seed).sample(eligible, record_limit),
                key=lambda item: item[0].name,
            )

    cohort = _set_name(root, set_name)
    records: list[ChallengeRecord] = []
    event_counts = Counter()
    invalid_counts = Counter()
    without_observations = 0
    for path, outcome in eligible:
        rows = _rows(path)
        observations: list[Observation] = []
        for row in rows:
            minutes = _minutes(row, path)
            if minutes >= cutoff_minutes:
                break
            for source, parameter in SOURCE_MAP.items():
                value = _number(row.get(source))
                low, high = BOUNDS[source]
                if value is None:
                    continue
                if not low <= value <= high:
                    invalid_counts[source] += 1
                    continue
                observations.append(Observation(minutes, parameter, value))
                event_counts[parameter] += 1
        if not observations:
            without_observations += 1
            continue
        records.append(ChallengeRecord(
            record_id=_record_id(path),
            observations=tuple(observations),
            outcome=outcome,
            site_id=cohort,
        ))

    records.sort(key=lambda record: record.record_id)
    report = {
        "input_window_hours": input_hours,
        "files_available": len(paths),
        "eligible_before_limit": eligible_before_limit,
        "eligible_outcome_counts_before_limit": outcome_before_limit,
        "selected_after_limit": len(eligible),
        "records_with_observations": len(records),
        "selected_without_observations": without_observations,
        "outcome_counts": dict(Counter(record.outcome for record in records)),
        "event_counts": dict(event_counts),
        "out_of_bounds_counts": dict(invalid_counts),
        "rejected_records": dict(rejected),
        "cohort": cohort,
        "record_limit": record_limit,
        "selection_seed": selection_seed if record_limit is not None else None,
        "selection_rule": "all records with follow-up after the landmark and no positive SepsisLabel in the input window",
        "outcome": "any SepsisLabel == 1 at or after the landmark",
        "window": "ICULOS-relative time 0 <= hour < input_hours; only pre-landmark measurements enter the kernel",
        "source_map": SOURCE_MAP,
        "physiological_bounds": BOUNDS,
        "leakage_control": "exclude pre-landmark positives; ignore all post-landmark measurements when constructing the kernel",
    }
    return records, report
