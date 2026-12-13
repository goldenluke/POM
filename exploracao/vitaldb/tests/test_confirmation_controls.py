from __future__ import annotations

import unittest
from fractions import Fraction as F

from analysis_core import LongitudinalRecord
from confirmation_controls import fixed_phase_risk, phase_revealed_block


class ConfirmationControlTests(unittest.TestCase):
    def test_fixed_phase_collisions_reduce_to_pairwise_diameter(self) -> None:
        records = [
            LongitudinalRecord(str(index), str(index), tuple([F(80)] * 240), target, F(1))
            for index, target in enumerate((F(0), F(1, 2), F(1)))
        ]
        allocation = (1, 1, 1, 1, 1, 1, 1, 1)
        self.assertEqual(fixed_phase_risk(records, allocation), F(10))
        revealed = phase_revealed_block(records, allocation)
        self.assertEqual(revealed["risk"], F(10))
        self.assertEqual(revealed["states"], 30)


if __name__ == "__main__":
    unittest.main()
