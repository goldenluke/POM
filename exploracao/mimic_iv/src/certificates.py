"""Verificações de certificados retornados pelo solver racional."""

from __future__ import annotations

from typing import Any


def verify_pom(result: dict[str, Any]) -> dict[str, Any]:
    if "kernel" not in result or "global" not in result:
        return {"status": "inconclusivo", "reason": "POM ausente"}
    global_result = result["global"]
    exact = bool(result["kernel"].get("row_mass_exact")) and global_result.get("gap_exact") == "0"
    pair = result.get("pair_restricted", {})
    profile = result.get("profile_subproblem", {})
    collective = result.get("collective_comparison", {})
    exhaustive = bool(profile.get("exhaustive")) and profile.get("subset_count") == profile.get("expected_subset_count")
    pair_exact = bool(pair.get("all_pairs_exact")) and bool(collective.get("global_exact_equals_pair_exact"))
    conforming = exact and exhaustive and pair_exact
    return {
        "status": "conforme" if conforming else "inconclusivo",
        "global_gap_zero": global_result.get("gap_exact") == "0",
        "kernel_row_mass_exact": bool(result["kernel"].get("row_mass_exact")),
        "pair_count": pair.get("pairs", 0),
        "exhaustive_subsets": exhaustive,
        "all_pairs_exact": bool(pair.get("all_pairs_exact")),
        "pair_attains_global_exact": bool(collective.get("global_exact_equals_pair_exact")),
        "scope": "certificado para o kernel finito, os 255 subconjuntos e a instância executados",
    }
