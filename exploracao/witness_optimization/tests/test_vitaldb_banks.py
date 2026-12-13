import json
from fractions import Fraction as F
from types import SimpleNamespace

import run_vitaldb_exploratory as exploratory
from run_vitaldb_exploratory import (
    build_block_banks,
    catalog_input_digest,
    certificate_path,
    read_profiles,
    selected_allocations,
)


def _record(target: F = F(1), first: F | None = F(80)) -> exploratory.LongitudinalRecord:
    return exploratory.LongitudinalRecord(
        subjectid="subject",
        caseid="case",
        minutes=(first,) + (F(80),) * 239,
        target=target,
        coverage=F(1),
    )


def test_catalog_digest_depends_on_all_ordered_input_data() -> None:
    baseline = ((_record(),),)
    equal_copy = ((_record(),),)
    changed_target = ((_record(target=F(2)),),)
    changed_trajectory = ((_record(first=F(81)),),)

    assert catalog_input_digest(baseline) == catalog_input_digest(equal_copy)
    assert catalog_input_digest(baseline) != catalog_input_digest(changed_target)
    assert catalog_input_digest(baseline) != catalog_input_digest(changed_trajectory)


def test_catalog_cache_binds_digest_and_complete_certificate(
    monkeypatch, tmp_path
) -> None:
    allocation = (2, 2, 2, 2, 0, 0, 0, 0)
    digest = catalog_input_digest(((_record(),),))
    certificate = exploratory.catalog_block_certificate(
        {
            "lower": F(1, 3),
            "upper": F(1, 3),
            "gap": F(0),
            "decoder": [F(1, 2)],
            "prior": [F(1)],
            "signed": [[F(0)]],
            "optimal": True,
            "method": "exact_test",
        }
    )
    result = {
        "cache_schema": exploratory.CATALOG_CACHE_SCHEMA,
        "code_fingerprint": exploratory.CATALOG_CODE_FINGERPRINT,
        "input_digest": digest,
        "allocation": allocation,
        "block_risks": [F(1, 3)],
        "block_methods": ["exact_test"],
        "block_certificates": [certificate],
        "joint_vertex_repairs": 0,
        "mean_risk": F(1, 3),
        "max_risk": F(1, 3),
        "evaluation_seconds": 0.0,
    }
    monkeypatch.setattr(exploratory, "CACHE", tmp_path)
    exploratory.write_catalog_cache(result)

    loaded = exploratory.read_catalog_cache(allocation, digest, 1)
    assert loaded is not None
    assert loaded["block_certificates"] == [certificate]
    assert loaded["block_risks"] == [F(1, 3)]
    assert exploratory.read_catalog_cache(allocation, "0" * 64, 1) is None


def test_global_banks_reuse_preexisting_certificate_priors() -> None:
    banks = build_block_banks(read_profiles())
    allocations = selected_allocations()
    stored = {
        name: json.loads(certificate_path(allocation).read_text(encoding="utf-8"))
        for name, allocation in allocations.items()
    }

    for block_index, block_banks in enumerate(banks):
        priors = {
            tuple(
                F(value)
                for value in stored[name]["blocks"][block_index]["certificate"][
                    "dual"
                ]["prior"]
            )
            for name in ("uniform", "guided", "random_baseline")
        }
        random_prior = tuple(
            F(value)
            for value in stored["random_baseline"]["blocks"][block_index][
                "certificate"
            ]["dual"]["prior"]
        )
        assert set(block_banks["global_bank"]) == priors
        assert block_banks["one_global"] == (random_prior,)


def test_screening_time_includes_candidate_kernel_construction(monkeypatch) -> None:
    monkeypatch.setattr(
        exploratory,
        "_BLOCKS",
        ((SimpleNamespace(target=F(0)),),),
    )
    monkeypatch.setattr(
        exploratory,
        "_BANKS",
        ({"bank": ((F(1),),)},),
    )
    monkeypatch.setattr(
        exploratory,
        "build_kernel",
        lambda block, allocation: ([[F(1)]], None),
    )
    monkeypatch.setattr(
        exploratory,
        "dual_bayes_certificate",
        lambda kernel, targets, prior, scales: {"value": F(7, 10)},
    )
    clock = iter((0.0, 2.0, 10.0, 13.0))
    monkeypatch.setattr(exploratory.time, "perf_counter", lambda: next(clock))

    result = exploratory.screening_worker((1,))

    assert result["mean_lower_bounds"]["bank"] == F(7, 10)
    assert result["kernel_construction_seconds"] == 2.0
    assert result["method_dual_seconds"]["bank"] == 3.0
