from fractions import Fraction as F

import numpy as np

from external_benchmark import (
    DatasetSpec,
    build_candidate_catalog,
    build_candidate_kernel,
    load_benchmark_datasets,
    run_dataset_benchmark,
)


def test_packaged_datasets_are_frozen_and_target_sizes_match() -> None:
    datasets = {dataset.name: dataset for dataset in load_benchmark_datasets()}
    assert set(datasets) == {"synthetic", "diabetes", "digits"}
    assert len(datasets["synthetic"].targets) == 128
    assert len(datasets["diabetes"].targets) == 192
    assert len(datasets["digits"].targets) == 256
    assert datasets["diabetes"].features.shape[1] == 10
    assert datasets["digits"].features.shape[1] == 64


def test_kernel_is_exactly_stochastic_and_reproducible() -> None:
    dataset = load_benchmark_datasets()[0]
    first = build_candidate_kernel(dataset.features, 7, dataset.seed)
    second = build_candidate_kernel(dataset.features, 7, dataset.seed)
    assert first == second
    assert len(first) == 128
    assert len(first[0]) == 16
    assert all(sum(row, F(0)) == 1 for row in first)


def test_catalog_has_distinct_target_blind_candidates() -> None:
    dataset = load_benchmark_datasets()[0]
    altered = DatasetSpec(
        name=dataset.name,
        features=dataset.features.copy(),
        targets=tuple(reversed(dataset.targets)),
        selected_indices=dataset.selected_indices,
        source=dataset.source,
        seed=dataset.seed,
    )
    original_catalog = build_candidate_catalog(dataset, representations=8)
    altered_catalog = build_candidate_catalog(altered, representations=8)
    assert original_catalog == altered_catalog
    assert len(set(original_catalog)) == 8


def test_small_benchmark_preserves_best_upper_and_safe_discards() -> None:
    features = np.asarray(
        [
            [index, index % 3, (index * index) % 7, index % 5]
            for index in range(24)
        ],
        dtype=np.int64,
    )
    dataset = DatasetSpec(
        name="test",
        features=features,
        targets=tuple(F((3 * index + index % 4) % 11) for index in range(24)),
        selected_indices=tuple(range(24)),
        source="unit_test",
        seed=123,
    )
    result = run_dataset_benchmark(dataset, representations=8, repeats=1)
    assert result["representations"] == 8
    assert result["false_discards"] == 0
    assert result["best_upper_preserved"]
    assert result["solved_globally"] + result["eliminated"] == 8
