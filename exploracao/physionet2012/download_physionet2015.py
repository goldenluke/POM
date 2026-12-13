#!/usr/bin/env python3
"""Baixa uma amostra estratificada pré-especificada do Challenge 2015."""

from __future__ import annotations

import argparse
import hashlib
import json
import random
import re
import shutil
import urllib.request
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


BASE = "https://physionet.org/files/challenge-2015/1.0.0"
HREF = re.compile(r'href="([^"]+[.]hea)"')


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def download(url: str, destination: Path, retries: int = 4) -> None:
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


def header_label(path: Path) -> tuple[str, int] | None:
    lines = [line.strip() for line in path.read_text(encoding="utf-8", errors="replace").splitlines() if line.strip()]
    comments = [line[1:] for line in lines if line.startswith("#")]
    if len(comments) != 2 or comments[1] not in {"True alarm", "False alarm"}:
        return None
    return comments[0], int(comments[1] == "True alarm")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parents[1] / "physionet2015" / "data")
    parser.add_argument("--quota-per-stratum", type=int, default=20)
    parser.add_argument("--seed", type=int, default=20261210)
    parser.add_argument("--workers", type=int, default=12)
    args = parser.parse_args()
    if args.quota_per_stratum < 1:
        parser.error("--quota-per-stratum deve ser positivo")
    output = args.output.resolve()
    headers = output / "headers"
    selected_root = output / "selected"
    selected_root.mkdir(parents=True, exist_ok=True)
    index_path = output / "training_index.html"
    download(f"{BASE}/training/", index_path)
    names = sorted(set(HREF.findall(index_path.read_text(encoding="utf-8"))))
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        list(pool.map(lambda name: download(f"{BASE}/training/{name}", headers / name), names))
    groups: dict[tuple[str, int], list[str]] = defaultdict(list)
    invalid: list[str] = []
    for name in names:
        label = header_label(headers / name)
        if label is None:
            invalid.append(name)
        else:
            groups[label].append(name)
    rng = random.Random(args.seed)
    selected: list[str] = []
    for stratum in sorted(groups):
        candidates = sorted(groups[stratum])
        selected.extend(rng.sample(candidates, min(args.quota_per_stratum, len(candidates))))
    selected.sort()
    for name in selected:
        shutil.copy2(headers / name, selected_root / name)
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        list(pool.map(
            lambda name: download(f"{BASE}/training/{Path(name).stem}.mat", selected_root / f"{Path(name).stem}.mat"),
            selected,
        ))
    download(f"{BASE}/LICENSE.txt", output / "LICENSE.txt")
    inventory = {
        str(path.relative_to(output)): {"bytes": path.stat().st_size, "sha256": sha256(path)}
        for path in sorted(selected_root.iterdir()) if path.is_file()
    }
    available_counts = Counter(header_label(headers / name) for name in names if header_label(headers / name) is not None)
    selected_counts = Counter(header_label(selected_root / name) for name in selected)
    manifest = {
        "source": BASE,
        "doi": "10.13026/c9fg-a467",
        "access": "open",
        "license": "Open Data Commons Attribution License v1.0",
        "selection": {
            "seed": args.seed,
            "quota_per_alarm_type_and_label": args.quota_per_stratum,
            "rule": "uniform sample without replacement within each alarm-type x adjudication stratum",
            "valid_headers_available": sum(available_counts.values()),
            "invalid_headers_excluded": invalid,
            "available_counts": {f"{key[0]}|{key[1]}": value for key, value in sorted(available_counts.items())},
            "selected_counts": {f"{key[0]}|{key[1]}": value for key, value in sorted(selected_counts.items())},
            "selected_records": [Path(name).stem for name in selected],
        },
        "files": inventory,
    }
    (output / "download_manifest.json").write_text(json.dumps(manifest, ensure_ascii=False, indent=2), encoding="utf-8")
    print(json.dumps({"selected_records": len(selected), "invalid_headers": len(invalid), "output": str(output)}, ensure_ascii=False))


if __name__ == "__main__":
    main()
