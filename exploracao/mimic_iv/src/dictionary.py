"""Validação dos códigos de laboratório e de monitorização usados na análise."""

from __future__ import annotations

import csv
import gzip
from pathlib import Path
from typing import Any


def _read(path: Path) -> list[dict[str, str]]:
    with gzip.open(path, "rt", encoding="utf-8", newline="") as handle:
        return list(csv.DictReader(handle))


def load_dictionaries(root: Path) -> tuple[dict[int, dict[str, str]], dict[int, dict[str, str]]]:
    lab = {int(row["itemid"]): row for row in _read(root / "hosp" / "d_labitems.csv.gz")}
    items = {int(row["itemid"]): row for row in _read(root / "icu" / "d_items.csv.gz")}
    return lab, items


def validate_config(root: Path, config: dict[str, Any]) -> dict[str, Any]:
    lab, items = load_dictionaries(root)
    checked: list[dict[str, Any]] = []
    failures: list[str] = []
    for name, expected in config["lab_items"].items():
        itemid = int(expected["itemid"])
        actual = lab.get(itemid)
        ok = bool(actual and all(actual.get(key) == expected[key] for key in ("label", "fluid", "category")))
        if not ok:
            failures.append(f"lab:{name}:{itemid}")
        checked.append({"domain": "lab", "name": name, "itemid": itemid, "expected": expected, "actual": actual, "pass": ok})
    for name, expected in config["chart_items"].items():
        itemid = int(expected["itemid"])
        actual = items.get(itemid)
        ok = bool(actual and actual.get("label") == expected["label"] and actual.get("linksto") == expected["linksto"])
        if not ok:
            failures.append(f"chart:{name}:{itemid}")
        checked.append({"domain": "chart", "name": name, "itemid": itemid, "expected": expected, "actual": actual, "pass": ok})
    for name, options in config["output_items"].items():
        for expected in options:
            itemid = int(expected["itemid"])
            actual = items.get(itemid)
            ok = bool(actual and actual.get("label") == expected["label"] and actual.get("linksto") == "outputevents")
            if not ok:
                failures.append(f"output:{name}:{itemid}")
            checked.append({"domain": "output", "name": name, "itemid": itemid, "expected": expected, "actual": actual, "pass": ok})
    return {"pass": not failures, "failures": failures, "checked": checked, "lab_dictionary_rows": len(lab), "icu_dictionary_rows": len(items)}
