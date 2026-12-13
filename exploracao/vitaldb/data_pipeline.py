"""Leitura verificável das trilhas VitalDB e construção de trajetórias por minuto."""

from __future__ import annotations

import csv
import gzip
import hashlib
import json
import math
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from typing import Any, Iterable

from analysis_core import LongitudinalRecord, block_order_key, median_fraction
from stage_gate import authorization


ROOT = Path(__file__).resolve().parent


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def finite_fraction(text: str) -> F | None:
    """Converte decimal finito sem introduzir arredondamento binário."""

    try:
        value = F(text.strip())
    except (ValueError, ZeroDivisionError):
        return None
    return value if math.isfinite(float(value)) else None


def case_operation_starts(path: Path) -> dict[str, F]:
    starts: dict[str, F] = {}
    with path.open(newline="", encoding="utf-8-sig") as handle:
        for row in csv.DictReader(handle):
            start = finite_fraction(row.get("opstart", ""))
            if start is not None:
                starts[row["caseid"]] = start
    return starts


def minute_medians(
    path: Path,
    operation_start: F,
    *,
    minutes: int = 240,
    low: F = F(20),
    high: F = F(160),
) -> tuple[F | None, ...]:
    """Agrega por mediana as medições válidas da janela pós-opstart."""

    bins: list[list[F]] = [[] for _ in range(minutes)]
    with gzip.open(path, "rt", newline="", encoding="utf-8-sig") as handle:
        reader = csv.reader(handle)
        header = next(reader, None)
        if header is None or len(header) < 2 or header[0] != "Time":
            raise ValueError(f"cabeçalho de trilha inválido: {path}")
        for row in reader:
            if len(row) < 2:
                continue
            timestamp = finite_fraction(row[0])
            value = finite_fraction(row[1])
            if timestamp is None or value is None or value < low or value > high:
                continue
            relative = timestamp - operation_start
            if relative < 0 or relative >= minutes * 60:
                continue
            minute = int(relative // 60)
            bins[minute].append(value)
    return tuple(median_fraction(values) if values else None for values in bins)


def record_from_track(
    item: dict[str, Any],
    operation_start: F,
    root: Path = ROOT,
) -> LongitudinalRecord:
    path = root / item["file"]
    if not path.is_file() or sha256(path) != item["sha256"]:
        raise ValueError(f"hash de trilha divergente: {item.get('tid', 'desconhecida')}")
    trajectory = minute_medians(path, operation_start)
    covered = [value for value in trajectory if value is not None]
    coverage = F(len(covered), len(trajectory))
    target = (
        F(sum(value < 65 for value in covered), len(covered))
        if covered
        else F(0)
    )
    return LongitudinalRecord(
        subjectid=str(item["subjectid"]),
        caseid=str(item["caseid"]),
        minutes=trajectory,
        target=target,
        coverage=coverage,
    )


def load_stage_records(
    stage: str,
    *,
    root: Path = ROOT,
    minimum_coverage: F = F(3, 4),
) -> tuple[list[LongitudinalRecord], dict[str, Any]]:
    """Lê somente um estágio autorizado e verifica todos os hashes privados."""

    gate = authorization(stage, root)
    if not gate["authorized"]:
        raise PermissionError(f"estágio bloqueado: {gate['reasons']}")
    manifest_path = root / "private" / f"{stage}_download_manifest.json"
    if not manifest_path.is_file():
        raise FileNotFoundError(f"manifesto privado ausente: {manifest_path.name}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    if manifest.get("stage") != stage or not isinstance(manifest.get("files"), list):
        raise ValueError("manifesto de download inválido")
    config = json.loads(
        (root / "config" / "metadata_protocol.json").read_text(encoding="utf-8")
    )
    if stage == "development":
        expected_manifest_hash = config["amendment"]["development_download_manifest_sha256"]
        if sha256(manifest_path) != expected_manifest_hash:
            raise ValueError("manifesto de desenvolvimento não coincide com a emenda")
    elif manifest.get("protocol_sha256") != gate["protocol_sha256"]:
        raise ValueError("manifesto de download referencia outro protocolo")

    starts = case_operation_starts(root / "data" / "cases.csv")
    records: list[LongitudinalRecord] = []
    excluded_no_start = 0
    excluded_coverage = 0
    track_counts: dict[str, int] = defaultdict(int)
    for item in manifest["files"]:
        operation_start = starts.get(str(item["caseid"]))
        if operation_start is None:
            excluded_no_start += 1
            continue
        record = record_from_track(item, operation_start, root)
        track_counts[str(item["tname"])] += 1
        if record.coverage < minimum_coverage:
            excluded_coverage += 1
            continue
        records.append(record)
    audit = {
        "stage": stage,
        "downloaded_tracks": len(manifest["files"]),
        "eligible_records": len(records),
        "excluded_missing_operation_start": excluded_no_start,
        "excluded_below_coverage": excluded_coverage,
        "minimum_coverage": str(minimum_coverage),
        "track_counts": dict(sorted(track_counts.items())),
        "download_manifest_sha256": sha256(manifest_path),
        "all_track_hashes_verified": True,
    }
    return records, audit


def disjoint_blocks(
    records: Iterable[LongitudinalRecord],
    salt: str,
    block_size: int = 8,
) -> tuple[list[tuple[LongitudinalRecord, ...]], tuple[LongitudinalRecord, ...]]:
    if block_size < 2:
        raise ValueError("bloco deve conter ao menos dois históricos")
    ordered = sorted(records, key=lambda record: block_order_key(record.subjectid, salt))
    complete = len(ordered) // block_size
    blocks = [
        tuple(ordered[index * block_size : (index + 1) * block_size])
        for index in range(complete)
    ]
    return blocks, tuple(ordered[complete * block_size :])
