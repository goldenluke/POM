"""Leitura streaming, hashes e inspeção de tabelas CSV do MIMIC-IV."""

from __future__ import annotations

import csv
import gzip
import hashlib
import json
import os
from pathlib import Path
from typing import Any, Iterator


def open_text(path: Path):
    return gzip.open(path, "rt", encoding="utf-8", newline="") if path.suffix == ".gz" else path.open("rt", encoding="utf-8", newline="")


def iter_rows(path: Path) -> Iterator[dict[str, str]]:
    with open_text(path) as handle:
        yield from csv.DictReader(handle)


def read_rows(path: Path) -> list[dict[str, str]]:
    return list(iter_rows(path))


def count_rows(path: Path) -> int:
    return sum(1 for _ in iter_rows(path))


def sha256(path: Path, block_size: int = 1024 * 1024) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        while block := handle.read(block_size):
            digest.update(block)
    return digest.hexdigest()


def file_manifest(path: Path) -> dict[str, Any]:
    with open_text(path) as handle:
        reader = csv.reader(handle)
        header = next(reader)
        rows = sum(1 for _ in reader)
    return {
        "path": str(path),
        "bytes": path.stat().st_size,
        "sha256": sha256(path),
        "columns": header,
        "rows": rows,
    }


def parse_float(value: Any) -> float | None:
    if value is None or value == "":
        return None
    try:
        number = float(value)
    except (TypeError, ValueError):
        return None
    return number if number == number and abs(number) != float("inf") else None


def dump_json(path: Path, value: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True, default=str) + "\n", encoding="utf-8")


def verify_published_hashes(root: Path) -> dict[str, Any]:
    """Verify the SHA256SUMS.txt shipped with the downloaded dataset."""
    checksum_file = root / "SHA256SUMS.txt"
    checked = 0
    failures: list[str] = []
    for line in checksum_file.read_text(encoding="utf-8").splitlines():
        fields = line.split(maxsplit=1)
        if len(fields) != 2:
            continue
        expected, relative = fields
        path = root / relative
        checked += 1
        if not path.exists() or sha256(path) != expected:
            failures.append(relative)
    return {"checked": checked, "pass": not failures, "failures": failures, "manifest": str(checksum_file)}
