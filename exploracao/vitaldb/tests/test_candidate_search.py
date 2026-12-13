from __future__ import annotations

import unittest
from fractions import Fraction as F

from analysis_core import LongitudinalRecord
from candidate_search import guided_search, neighbors, random_catalog


def synthetic_blocks() -> list[tuple[LongitudinalRecord, ...]]:
    return [
        tuple(
            LongitudinalRecord(
                subjectid=str(index),
                caseid=str(index),
                minutes=tuple([F(50 + 20 * index)] * 240),
                target=F(index, 10),
                coverage=F(1),
            )
            for index in range(3)
        )
    ]


class CandidateGenerationTests(unittest.TestCase):
    def test_neighbors_preserve_cost_and_change_one_bit_pair(self) -> None:
        initial = (1, 1, 1, 1, 1, 1, 1, 1)
        generated = neighbors(initial)
        self.assertEqual(len(generated), 56)
        self.assertTrue(all(sum(candidate) == 8 for candidate in generated))
        self.assertTrue(all(set(candidate) <= {0, 1, 2} for candidate in generated))

    def test_random_catalog_is_seeded_unique_and_cost_matched(self) -> None:
        first = random_catalog(7, 50)
        second = random_catalog(7, 50)
        self.assertEqual(first, second)
        self.assertEqual(len(first), len(set(first)))
        self.assertTrue(all(sum(candidate) == 8 for candidate in first))

    def test_guided_search_respects_exact_evaluation_budget(self) -> None:
        blocks = synthetic_blocks()

        def evaluate(allocation: tuple[int, ...]):
            prior = [F(1, 3)] * 3
            return {
                "allocation": allocation,
                "mean_risk": F(sum(index * bits for index, bits in enumerate(allocation)), 100),
                "block_results": [{"prior": prior}],
            }

        results = guided_search(blocks, evaluate, maximum_evaluations=12, beam_width=3)
        self.assertEqual(len(results), 12)
        self.assertEqual(results, sorted(results, key=lambda item: (item["mean_risk"], item["allocation"])))


if __name__ == "__main__":
    unittest.main()
