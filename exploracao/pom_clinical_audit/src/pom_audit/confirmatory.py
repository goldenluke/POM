"""Validação fail-closed do contrato de uma execução confirmatória."""

from __future__ import annotations

from typing import Any


def assess_confirmatory_readiness(
    protocol: dict[str, Any],
    candidate: dict[str, Any] | None,
) -> dict[str, Any]:
    checks: list[dict[str, Any]] = []

    def check(name: str, passed: bool, observed: Any, required: Any) -> None:
        checks.append(
            {"check": name, "passed": bool(passed), "observed": observed, "required": required}
        )

    if candidate is None:
        return {
            "ready": False,
            "decision": "stop_without_confirmatory_analysis",
            "checks": [
                {
                    "check": "candidate_source_manifest_present",
                    "passed": False,
                    "observed": None,
                    "required": True,
                }
            ],
        }

    source = str(candidate.get("source", ""))
    check("source_not_previously_used", source not in protocol["forbidden_sources"], source, "not_forbidden")
    check("availability_clock", bool(candidate.get("availability_clock")), candidate.get("availability_clock"), True)
    check("patient_identity", bool(candidate.get("patient_identity")), candidate.get("patient_identity"), True)
    check(
        "eligible_patients",
        int(candidate.get("eligible_patients", 0)) >= int(protocol["minimum_confirmatory_patients"]),
        int(candidate.get("eligible_patients", 0)),
        int(protocol["minimum_confirmatory_patients"]),
    )
    check(
        "patient_disjoint_blocks",
        int(candidate.get("patient_disjoint_blocks", 0)) >= int(protocol["minimum_confirmatory_blocks"]),
        int(candidate.get("patient_disjoint_blocks", 0)),
        int(protocol["minimum_confirmatory_blocks"]),
    )
    check("targets_unopened", candidate.get("targets_opened") is False, candidate.get("targets_opened"), False)
    check("source_hash_present", bool(candidate.get("source_sha256")), bool(candidate.get("source_sha256")), True)
    check("ethics_and_terms_cleared", bool(candidate.get("ethics_and_terms_cleared")), candidate.get("ethics_and_terms_cleared"), True)
    ready = all(row["passed"] for row in checks)
    return {
        "ready": ready,
        "decision": "confirmatory_analysis_authorized" if ready else "stop_without_confirmatory_analysis",
        "checks": checks,
    }
