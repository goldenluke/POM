#!/usr/bin/env python3
"""Baixa somente os segmentos numéricos b, pré-T0, do Challenge 2009."""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


BASE = "https://physionet.org/files/challenge-2009/1.0.0"
RECORDS = [("a", value) for value in range(101, 111)] + [("b", value) for value in range(201, 241)]


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def download(url: str, destination: Path, retries: int = 6) -> None:
    destination.parent.mkdir(parents=True, exist_ok=True)
    if destination.exists() and destination.stat().st_size > 0:
        return
    temporary = destination.with_suffix(destination.suffix + ".part")
    error: Exception | None = None
    for _ in range(retries):
        try:
            with urllib.request.urlopen(url, timeout=120) as source, temporary.open("wb") as target:
                shutil.copyfileobj(source, target)
            temporary.replace(destination)
            return
        except Exception as caught:
            error = caught
    raise RuntimeError(f"falha ao baixar {url}") from error


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parents[1] / "physionet2009" / "data")
    parser.add_argument("--workers", type=int, default=8)
    args = parser.parse_args()
    output = args.output.resolve()
    numerics = output / "numerics_b"
    tasks: list[tuple[str, Path]] = []
    for cohort, record_id in RECORDS:
        for suffix in ("hea", "dat"):
            name = f"{record_id}bn.{suffix}"
            tasks.append((f"{BASE}/test-set-{cohort}/{record_id}b/{name}", numerics / name))
    for name in ("event-1-answers.txt", "event-2-answers.txt"):
        tasks.append((f"{BASE}/{name}", output / name))
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        list(pool.map(lambda task: download(*task), tasks))
    inventory = {
        str(path.relative_to(output)): {"bytes": path.stat().st_size, "sha256": sha256(path)}
        for _, path in sorted(tasks, key=lambda item: str(item[1]))
    }
    manifest = {
        "source": BASE,
        "access": "open",
        "license": "Open Data Commons Attribution License v1.0",
        "license_url": "https://physionet.org/content/challenge-2009/view-license/1.0.0/",
        "protocol": "one official numeric b segment ending at T0 for each of 50 test patients",
        "records": len(RECORDS),
        "files": inventory,
    }
    (output / "download_manifest.json").write_text(json.dumps(manifest, ensure_ascii=False, indent=2), encoding="utf-8")
    print(json.dumps({"records": len(RECORDS), "files": len(tasks), "output": str(output)}, ensure_ascii=False))


if __name__ == "__main__":
    main()
