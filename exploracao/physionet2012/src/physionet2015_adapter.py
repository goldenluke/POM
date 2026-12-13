"""Adaptador dos sinais pré-alarme do PhysioNet Challenge 2015."""

from __future__ import annotations

import re
from collections import Counter
from pathlib import Path
from typing import Any

import numpy as np
from scipy.io import loadmat

from .loader import ChallengeRecord, Observation


PARAMETERS = ("ECG", "PLETH", "ABP", "RESP")
QUANTIZATION = {"ECG": 0.1, "PLETH": 0.05, "ABP": 5.0, "RESP": 0.05}
BOUNDS = {"ECG": (-10.0, 10.0), "PLETH": (-10.0, 10.0), "ABP": (-10.0, 320.0), "RESP": (-10.0, 10.0)}
ECG_SIGNALS = {"I", "II", "III", "V", "MCL", "aVR", "aVL", "aVF"}
_CALIBRATION = re.compile(r"^(?P<gain>[-+0-9.eE]+)(?:\((?P<baseline>[-+0-9]+)\))?/(?P<unit>\S+)$")
_IDENTIFIER = re.compile(r"^(?P<prefix>[abftv])(?P<number>\d+)(?P<suffix>[ls])$")


def _record_id(name: str) -> int:
    match = _IDENTIFIER.match(name)
    if match is None:
        raise ValueError(f"identificador inesperado: {name}")
    prefix = {"a": 1, "b": 2, "f": 3, "t": 4, "v": 5}[match.group("prefix")]
    suffix = {"l": 1, "s": 2}[match.group("suffix")]
    return prefix * 1_000_000 + int(match.group("number")) * 10 + suffix


def _parameter(signal_name: str) -> str:
    if signal_name in {"PLETH", "ABP", "RESP"}:
        return signal_name
    if signal_name in ECG_SIGNALS:
        return "ECG"
    raise ValueError(f"canal fisiológico não mapeado: {signal_name}")


def parse_header(path: str | Path) -> dict[str, Any]:
    path = Path(path)
    lines = [line.strip() for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
    first = lines[0].split()
    if len(first) != 4:
        raise ValueError(f"primeira linha inválida em {path}")
    name, n_signals, frequency, n_samples = first[0], int(first[1]), float(first[2]), int(first[3])
    signal_lines = [line for line in lines[1:] if not line.startswith("#")]
    comments = [line[1:] for line in lines[1:] if line.startswith("#")]
    if len(signal_lines) != n_signals or len(comments) != 2:
        raise ValueError(f"estrutura de cabeçalho inesperada em {path}")
    if comments[1] not in {"True alarm", "False alarm"}:
        raise ValueError(f"rótulo de alarme inválido em {path}: {comments[1]!r}")
    signals = []
    for line in signal_lines:
        fields = line.split()
        if len(fields) < 9 or not fields[1].startswith("16"):
            raise ValueError(f"sinal WFDB inválido em {path}: {line!r}")
        match = _CALIBRATION.match(fields[2])
        if match is None:
            raise ValueError(f"calibração inválida em {path}: {fields[2]!r}")
        signals.append({
            "gain": float(match.group("gain")),
            "baseline": int(match.group("baseline") or fields[4]),
            "unit": match.group("unit"),
            "source_name": " ".join(fields[8:]),
            "parameter": _parameter(" ".join(fields[8:])),
        })
    return {
        "name": name,
        "n_signals": n_signals,
        "frequency": frequency,
        "n_samples": n_samples,
        "alarm_type": comments[0],
        "outcome": int(comments[1] == "True alarm"),
        "signals": signals,
    }


def _record(path: Path) -> tuple[ChallengeRecord, dict[str, Any]]:
    header = parse_header(path)
    frequency = header["frequency"]
    if frequency <= 0 or not frequency.is_integer():
        raise ValueError(f"frequência não inteira em {path}: {frequency}")
    samples_per_second = int(frequency)
    prealarm_samples = 300 * samples_per_second
    if header["n_samples"] < prealarm_samples:
        raise ValueError(f"menos de cinco minutos antes do alarme em {path}")
    matrix = np.asarray(loadmat(path.with_suffix(".mat"))["val"])
    if matrix.shape != (header["n_signals"], header["n_samples"]):
        raise ValueError(f"dimensão MATLAB incompatível em {path}: {matrix.shape}")
    matrix = matrix[:, :prealarm_samples]
    observations: list[Observation] = []
    rejected = Counter()
    for index, signal in enumerate(header["signals"]):
        gain = signal["gain"]
        if not np.isfinite(gain) or gain == 0:
            rejected[f"{signal['parameter']}:invalid_gain"] += 1
            continue
        seconds = matrix[index].reshape(300, samples_per_second)
        for second, bucket in enumerate(seconds):
            valid = bucket[bucket != -32768]
            if valid.size == 0:
                rejected[f"{signal['parameter']}:missing_second"] += 1
                continue
            physical = (valid.astype(float) - signal["baseline"]) / gain
            value = float(np.median(physical))
            low, high = BOUNDS[signal["parameter"]]
            if not low <= value <= high:
                rejected[f"{signal['parameter']}:out_of_bounds"] += 1
                continue
            observations.append(Observation(second / 60.0, signal["parameter"], value))
    if not observations:
        raise ValueError(f"registro sem observações utilizáveis: {path}")
    return ChallengeRecord(
        record_id=_record_id(header["name"]),
        observations=tuple(observations),
        outcome=header["outcome"],
        window_alignment="trailing",
    ), {
        "source_id": header["name"],
        "alarm_type": header["alarm_type"],
        "outcome": header["outcome"],
        "source_signals": [signal["source_name"] for signal in header["signals"]],
        "rejected_observations": dict(rejected),
    }


def load_physionet2015_records(root: str | Path) -> tuple[list[ChallengeRecord], dict[str, Any]]:
    root = Path(root)
    paths = sorted(root.glob("*.hea"))
    if not paths:
        raise FileNotFoundError(f"nenhum cabeçalho .hea em {root}")
    records: list[ChallengeRecord] = []
    details: dict[str, Any] = {}
    for path in paths:
        record, detail = _record(path)
        records.append(record)
        details[str(record.record_id)] = detail
    records.sort(key=lambda record: record.record_id)
    alarm_counts = Counter((detail["alarm_type"], detail["outcome"]) for detail in details.values())
    return records, {
        "records": len(records),
        "outcome_counts": dict(Counter(record.outcome for record in records)),
        "alarm_type_outcome_counts": {f"{alarm}|{outcome}": count for (alarm, outcome), count in sorted(alarm_counts.items())},
        "parameters": list(PARAMETERS),
        "quantization": QUANTIZATION,
        "aggregation": "median physical value per channel in each non-overlapping second",
        "window": "first 300 seconds ending at the alarm; no post-alarm sample enters the kernel",
        "target": "expert-adjudicated true alarm versus false alarm",
        "physiological_bounds": BOUNDS,
        "record_details": details,
    }
