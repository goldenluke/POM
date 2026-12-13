#!/usr/bin/env python3
"""Planeja ou baixa somente a trilha MAP autorizada de um estágio VitalDB."""

from __future__ import annotations

import argparse
import csv
import gzip
import hashlib
import json
import urllib.request
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

from audit_metadata import numeric, split_name
from stage_gate import authorization


ROOT = Path(__file__).resolve().parent
API = "https://api.vitaldb.net"


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def stage_plan(stage: str) -> list[dict[str, str]]:
    config = json.loads(
        (ROOT / "config" / "metadata_protocol.json").read_text(encoding="utf-8")
    )
    groups = config["target_blind_eligibility"]["required_track_groups"]
    accepted = {name for names in groups.values() for name in names}
    tracks: dict[str, dict[str, str]] = defaultdict(dict)
    with (ROOT / "data" / "trks.csv").open(
        newline="",
        encoding="utf-8-sig",
    ) as handle:
        for row in csv.DictReader(handle):
            if row["tname"] in accepted:
                tracks[row["caseid"]][row["tname"]] = row["tid"]
    with (ROOT / "data" / "cases.csv").open(
        newline="",
        encoding="utf-8-sig",
    ) as handle:
        cases = list(csv.DictReader(handle))

    minimum_age = config["target_blind_eligibility"]["minimum_age_years"]
    minimum_duration = config["target_blind_eligibility"]["minimum_operation_duration_seconds"]
    eligible: list[dict[str, str]] = []
    for row in cases:
        age = numeric(row.get("age", ""))
        opstart = numeric(row.get("opstart", ""))
        opend = numeric(row.get("opend", ""))
        if age is None or age < minimum_age:
            continue
        if opstart is None or opend is None or opend - opstart < minimum_duration:
            continue
        names = tracks.get(row["caseid"], {})
        if any(not any(name in names for name in alternatives) for alternatives in groups.values()):
            continue
        if not row.get("subjectid"):
            continue
        eligible.append(row)
    first_by_subject: dict[str, dict[str, str]] = {}
    for row in sorted(eligible, key=lambda value: int(value["caseid"])):
        first_by_subject.setdefault(row["subjectid"], row)

    map_names = groups["map"]
    plan: list[dict[str, str]] = []
    for subjectid, row in first_by_subject.items():
        if split_name(subjectid, config["split"]) != stage:
            continue
        available = tracks[row["caseid"]]
        selected_name = next(name for name in map_names if name in available)
        track_id = available[selected_name]
        plan.append(
            {
                "subjectid": subjectid,
                "caseid": row["caseid"],
                "tname": selected_name,
                "tid": track_id,
                "url": f"{API}/{track_id}",
            }
        )
    return sorted(plan, key=lambda item: int(item["caseid"]))


def download_one(item: dict[str, str], destination: Path) -> dict[str, Any]:
    gzip_path = destination / f"{item['tid']}.csv.gz"
    if gzip_path.is_file():
        return {
            **item,
            "file": str(gzip_path.relative_to(ROOT)),
            "sha256": sha256(gzip_path),
            "bytes": gzip_path.stat().st_size,
            "resumed": True,
        }
    request = urllib.request.Request(
        item["url"],
        headers={
            "User-Agent": "POM-Audit-VitalDB/0.1",
            "Accept-Encoding": "gzip",
        },
    )
    with urllib.request.urlopen(request, timeout=120) as response:
        payload = response.read()
    if not payload.startswith(b"\x1f\x8b"):
        payload = gzip.compress(payload, mtime=0)
    temporary = destination / f".{item['tid']}.partial"
    temporary.write_bytes(payload)
    temporary.replace(gzip_path)
    return {
        **item,
        "file": str(gzip_path.relative_to(ROOT)),
        "sha256": sha256(gzip_path),
        "bytes": gzip_path.stat().st_size,
        "resumed": False,
    }


def parser() -> argparse.ArgumentParser:
    command = argparse.ArgumentParser()
    command.add_argument(
        "stage",
        choices=("development", "validation", "confirmation"),
    )
    command.add_argument("--plan-only", action="store_true")
    command.add_argument("--workers", type=int, default=8)
    return command


def main() -> int:
    args = parser().parse_args()
    gate = authorization(args.stage)
    if not gate["authorized"]:
        print(json.dumps(gate, indent=2, sort_keys=True, ensure_ascii=False))
        return 2
    plan = stage_plan(args.stage)
    summary = {
        "stage": args.stage,
        "authorized": True,
        "protocol_sha256": gate["protocol_sha256"],
        "planned_cases": len(plan),
        "map_track_counts": dict(sorted(Counter(item["tname"] for item in plan).items())),
        "track_values_accessed": not args.plan_only,
        "identifiers_emitted": False,
    }
    if args.plan_only:
        print(json.dumps(summary, indent=2, sort_keys=True, ensure_ascii=False))
        return 0
    if args.workers < 1 or args.workers > 32:
        raise ValueError("workers deve estar entre 1 e 32")
    destination = ROOT / "data" / "signals" / args.stage
    destination.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=args.workers) as executor:
        downloaded = list(
            executor.map(lambda item: download_one(item, destination), plan)
        )
    private_dir = ROOT / "private"
    private_dir.mkdir(parents=True, exist_ok=True)
    private_manifest = private_dir / f"{args.stage}_download_manifest.json"
    private_manifest.write_text(
        json.dumps(
            {
                "stage": args.stage,
                "protocol_sha256": gate["protocol_sha256"],
                "files": downloaded,
            },
            indent=2,
            sort_keys=True,
            ensure_ascii=False,
        )
        + "\n",
        encoding="utf-8",
    )
    summary.update(
        {
            "downloaded_files": len(downloaded),
            "resumed_files": sum(bool(item["resumed"]) for item in downloaded),
            "total_compressed_bytes": sum(int(item["bytes"]) for item in downloaded),
            "private_manifest_sha256": sha256(private_manifest),
        }
    )
    public_output = ROOT / "results" / f"{args.stage}_download_summary.json"
    public_output.write_text(
        json.dumps(summary, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(json.dumps(summary, indent=2, sort_keys=True, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
