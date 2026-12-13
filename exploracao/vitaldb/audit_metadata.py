#!/usr/bin/env python3
"""Audita elegibilidade e partições do VitalDB sem ler valores de sinais."""

from __future__ import annotations

import csv
import hashlib
import json
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parent


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def numeric(value: str) -> float | None:
    try:
        return float(value)
    except (TypeError, ValueError):
        return None


def split_name(subjectid: str, split: dict[str, Any]) -> str:
    token = f"{split['salt']}:{subjectid}".encode("utf-8")
    bucket = int.from_bytes(hashlib.sha256(token).digest()[:8], "big") % 100
    if split["development_buckets"][0] <= bucket <= split["development_buckets"][1]:
        return "development"
    if split["validation_buckets"][0] <= bucket <= split["validation_buckets"][1]:
        return "validation"
    if split["confirmation_buckets"][0] <= bucket <= split["confirmation_buckets"][1]:
        return "confirmation"
    raise ArithmeticError("bucket sem partição")


def main() -> int:
    config_path = ROOT / "config" / "metadata_protocol.json"
    cases_path = ROOT / "data" / "cases.csv"
    tracks_path = ROOT / "data" / "trks.csv"
    config = json.loads(config_path.read_text(encoding="utf-8"))
    expected = config["source"]
    actual_hashes = {
        "cases": sha256(cases_path),
        "tracks": sha256(tracks_path),
    }
    if actual_hashes != {
        "cases": expected["cases_sha256"],
        "tracks": expected["tracks_sha256"],
    }:
        raise ValueError("hash de índice VitalDB divergente do protocolo")

    groups = config["target_blind_eligibility"]["required_track_groups"]
    accepted_names = {
        track
        for names in groups.values()
        for track in names
    }
    tracks_by_case: dict[str, set[str]] = defaultdict(set)
    track_name_counts: Counter[str] = Counter()
    total_tracks = 0
    with tracks_path.open(newline="", encoding="utf-8-sig") as handle:
        for row in csv.DictReader(handle):
            total_tracks += 1
            name = row["tname"]
            track_name_counts[name] += 1
            if name in accepted_names:
                tracks_by_case[row["caseid"]].add(name)

    case_rows: list[dict[str, str]] = []
    with cases_path.open(newline="", encoding="utf-8-sig") as handle:
        case_rows.extend(csv.DictReader(handle))

    minimum_age = config["target_blind_eligibility"]["minimum_age_years"]
    minimum_duration = config["target_blind_eligibility"]["minimum_operation_duration_seconds"]
    exclusions: Counter[str] = Counter()
    eligible_rows: list[dict[str, str]] = []
    for row in case_rows:
        age = numeric(row.get("age", ""))
        opstart = numeric(row.get("opstart", ""))
        opend = numeric(row.get("opend", ""))
        if age is None or age < minimum_age:
            exclusions["age"] += 1
            continue
        if opstart is None or opend is None or opend - opstart < minimum_duration:
            exclusions["operation_duration"] += 1
            continue
        available = tracks_by_case.get(row["caseid"], set())
        missing = [
            group
            for group, names in groups.items()
            if not any(name in available for name in names)
        ]
        if missing:
            exclusions["missing_" + "+".join(missing)] += 1
            continue
        if not row.get("subjectid"):
            exclusions["missing_subjectid"] += 1
            continue
        eligible_rows.append(row)

    first_by_subject: dict[str, dict[str, str]] = {}
    for row in sorted(eligible_rows, key=lambda value: int(value["caseid"])):
        first_by_subject.setdefault(row["subjectid"], row)
    selected = list(first_by_subject.values())
    split_counts = Counter(
        split_name(row["subjectid"], config["split"])
        for row in selected
    )
    subject_sets = {
        name: {
            row["subjectid"]
            for row in selected
            if split_name(row["subjectid"], config["split"]) == name
        }
        for name in ("development", "validation", "confirmation")
    }
    pairwise_disjoint = all(
        not subject_sets[left] & subject_sets[right]
        for left, right in (
            ("development", "validation"),
            ("development", "confirmation"),
            ("validation", "confirmation"),
        )
    )
    output = {
        "audit_scope": "metadata_only_no_track_values_or_targets_read",
        "source_hashes": actual_hashes,
        "case_rows": len(case_rows),
        "track_rows": total_tracks,
        "distinct_track_names": len(track_name_counts),
        "required_track_name_counts": {
            name: track_name_counts[name] for name in sorted(accepted_names)
        },
        "eligible_cases_before_subject_deduplication": len(eligible_rows),
        "eligible_subjects_first_case": len(selected),
        "excluded_cases_by_first_failed_rule": dict(sorted(exclusions.items())),
        "split_subject_counts": dict(sorted(split_counts.items())),
        "split_subjects_pairwise_disjoint": pairwise_disjoint,
        "confirmation_track_values_accessed": False,
        "targets_computed": False,
        "identifiers_emitted": False,
        "protocol_sha256": sha256(config_path),
    }
    output_dir = ROOT / "results"
    output_dir.mkdir(parents=True, exist_ok=True)
    output_path = output_dir / "metadata_audit.json"
    output_path.write_text(
        json.dumps(output, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    manifest = {
        "result_sha256": sha256(output_path),
        "protocol_sha256": sha256(config_path),
        "script_sha256": sha256(Path(__file__)),
        "source_sha256": actual_hashes,
    }
    (output_dir / "metadata_manifest.json").write_text(
        json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(json.dumps(output, indent=2, sort_keys=True, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
