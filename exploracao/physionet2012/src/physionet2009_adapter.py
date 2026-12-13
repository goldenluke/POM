"""Adaptador dos segmentos numéricos pré-T0 do PhysioNet Challenge 2009."""

from __future__ import annotations

import re
from collections import Counter
from pathlib import Path
from typing import Any

import numpy as np

from .loader import ChallengeRecord, Observation


PARAMETERS = ("HR", "MAP", "SysABP", "DiasABP", "RespRate", "SpO2")
QUANTIZATION = {
    "HR": 5.0,
    "MAP": 5.0,
    "SysABP": 10.0,
    "DiasABP": 5.0,
    "RespRate": 2.0,
    "SpO2": 2.0,
}
SIGNAL_PRIORITY = {
    "HR": ("HR",),
    "MAP": ("ABP Mean", "ART Mean", "NBP Mean"),
    "SysABP": ("ABP Sys", "ART Sys", "NBP Sys"),
    "DiasABP": ("ABP Dias", "ART Dias", "NBP Dias"),
    "RespRate": ("RESP",),
    "SpO2": ("SpO2",),
}
BOUNDS = {
    "HR": (10.0, 300.0),
    "MAP": (10.0, 220.0),
    "SysABP": (20.0, 320.0),
    "DiasABP": (10.0, 220.0),
    "RespRate": (1.0, 100.0),
    "SpO2": (20.0, 100.0),
}

_CALIBRATION = re.compile(
    r"^(?P<gain>[-+0-9.eE]+|inf)(?:\((?P<baseline>[-+0-9]+)\))?/(?P<unit>\S+)$"
)


def read_answers(path: str | Path) -> dict[int, int]:
    answers: dict[int, int] = {}
    for raw in Path(path).read_text(encoding="utf-8").splitlines():
        if not raw.strip():
            continue
        fields = raw.split()
        if len(fields) != 2 or not fields[0].isdigit() or fields[1] not in {"H", "C"}:
            raise ValueError(f"linha de resposta inválida em {path}: {raw!r}")
        answers[int(fields[0])] = int(fields[1] == "H")
    if not answers:
        raise ValueError(f"nenhuma resposta em {path}")
    return answers


def _header(path: Path) -> tuple[int, float, int, list[dict[str, Any]]]:
    lines = [line.strip() for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
    first = lines[0].split()
    if len(first) < 4:
        raise ValueError(f"primeira linha WFDB inválida em {path}")
    n_signals, frequency, n_samples = int(first[1]), float(first[2]), int(first[3])
    if len(lines) != n_signals + 1:
        raise ValueError(f"número de sinais inconsistente em {path}")
    signals: list[dict[str, Any]] = []
    for line in lines[1:]:
        fields = line.split()
        if len(fields) < 9 or fields[1] != "16":
            raise ValueError(f"somente o formato WFDB 16 é aceito em {path}: {line!r}")
        match = _CALIBRATION.match(fields[2])
        if match is None:
            raise ValueError(f"calibração inválida em {path}: {fields[2]!r}")
        gain = float(match.group("gain"))
        baseline = int(match.group("baseline") or fields[4])
        signals.append({
            "gain": gain,
            "baseline": baseline,
            "unit": match.group("unit"),
            "name": " ".join(fields[8:]),
        })
    return n_signals, frequency, n_samples, signals


def _record(path: Path, outcome: int) -> tuple[ChallengeRecord, dict[str, Any]]:
    n_signals, frequency, n_samples, signals = _header(path)
    if frequency <= 0 or not frequency.is_integer():
        raise ValueError(f"frequência não inteira em {path}: {frequency}")
    binary_path = path.with_suffix(".dat")
    values = np.fromfile(binary_path, dtype="<i2")
    expected = n_signals * n_samples
    if values.size != expected:
        raise ValueError(f"tamanho de {binary_path} é {values.size}, esperado {expected}")
    values = values.reshape(n_samples, n_signals)
    samples_per_minute = int(frequency) * 60
    complete_minutes = n_samples // samples_per_minute
    if complete_minutes < 1:
        raise ValueError(f"registro sem minuto completo: {path}")

    observations: list[Observation] = []
    selected: dict[str, str] = {}
    rejected = Counter()
    by_name = {signal["name"]: index for index, signal in enumerate(signals)}
    for parameter, priorities in SIGNAL_PRIORITY.items():
        source = next((name for name in priorities if name in by_name), None)
        if source is None:
            continue
        index = by_name[source]
        metadata = signals[index]
        gain = metadata["gain"]
        if not np.isfinite(gain) or gain == 0:
            rejected[f"{parameter}:invalid_gain"] += 1
            continue
        selected[parameter] = source
        digital = values[: complete_minutes * samples_per_minute, index].reshape(
            complete_minutes, samples_per_minute
        )
        for minute, bucket in enumerate(digital):
            valid = bucket[bucket != -32768]
            if valid.size == 0:
                rejected[f"{parameter}:missing_minute"] += 1
                continue
            physical = (valid.astype(float) - metadata["baseline"]) / gain
            value = float(np.median(physical))
            low, high = BOUNDS[parameter]
            if not low <= value <= high:
                rejected[f"{parameter}:out_of_bounds"] += 1
                continue
            observations.append(Observation(float(minute), parameter, value))
    if not observations:
        raise ValueError(f"registro sem observações utilizáveis: {path}")
    record_id = int(re.match(r"(\d+)", path.stem).group(1))
    return ChallengeRecord(
        record_id=record_id,
        observations=tuple(observations),
        outcome=outcome,
        window_alignment="trailing",
    ), {
        "source_signals": selected,
        "complete_minutes": complete_minutes,
        "rejected_observations": dict(rejected),
    }


def load_physionet2009_records(
    root: str | Path,
    answers_a: str | Path | None = None,
    answers_b: str | Path | None = None,
) -> tuple[list[ChallengeRecord], dict[str, Any]]:
    """Lê um segmento ``b`` por paciente e o alvo oficial H/C.

    Os segmentos ``b`` terminam em T0. As medianas de cada minuto são mantidas
    com alinhamento à direita, de modo que janelas menores sempre selecionem o
    trecho mais recente antes da janela de previsão.
    """
    root = Path(root)
    answer_paths = [Path(path) for path in (answers_a, answers_b) if path is not None]
    if not answer_paths:
        answer_paths = [root.parent / "event-1-answers.txt", root.parent / "event-2-answers.txt"]
    answers: dict[int, int] = {}
    for path in answer_paths:
        overlap = set(answers) & set(read_answers(path))
        if overlap:
            raise ValueError(f"IDs repetidos entre arquivos de resposta: {sorted(overlap)}")
        answers.update(read_answers(path))
    paths = sorted(root.glob("*bn.hea"))
    if not paths:
        raise FileNotFoundError(f"nenhum cabeçalho *bn.hea em {root}")
    records: list[ChallengeRecord] = []
    details: dict[str, Any] = {}
    for path in paths:
        match = re.match(r"(\d+)bn$", path.stem)
        if match is None:
            raise ValueError(f"nome inesperado: {path.name}")
        record_id = int(match.group(1))
        if record_id not in answers:
            raise ValueError(f"resposta ausente para {record_id}")
        record, detail = _record(path, answers[record_id])
        records.append(record)
        details[str(record_id)] = detail
    records.sort(key=lambda record: record.record_id)
    return records, {
        "records": len(records),
        "outcome_counts": dict(Counter(record.outcome for record in records)),
        "parameters": list(PARAMETERS),
        "quantization": QUANTIZATION,
        "aggregation": "median of valid one-second numerics within each non-overlapping minute",
        "window": "official b segment ending at T0; trailing windows contain only pre-T0 data",
        "target": "official group H (AHE in the one-hour forecast window) versus C",
        "missing_code": -32768,
        "physiological_bounds": BOUNDS,
        "record_details": details,
    }
