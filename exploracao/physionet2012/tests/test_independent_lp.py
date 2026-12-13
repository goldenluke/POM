import unittest
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from independent_lp import geometric_binary_risk, lp_risk


class IndependentSolverTest(unittest.TestCase):
    def test_identical_observation_of_opposite_targets_has_half_risk(self):
        self.assertAlmostEqual(lp_risk([[1.0], [1.0]], [0, 1]), 0.5)

    def test_separated_observations_have_zero_risk(self):
        self.assertAlmostEqual(lp_risk([[1.0, 0.0], [0.0, 1.0]], [0, 1]), 0.0)

    def test_geometric_dual_matches_primal_risk(self):
        kernel = [
            [0.8, 0.2, 0.0],
            [0.1, 0.6, 0.3],
            [0.2, 0.3, 0.5],
            [0.0, 0.7, 0.3],
        ]
        targets = [0, 0, 1, 1]
        primal = lp_risk(kernel, targets)
        geometric = geometric_binary_risk(kernel, targets)
        self.assertAlmostEqual(geometric["risk"], primal)
        self.assertAlmostEqual(geometric["risk_from_l1"], primal)

    def test_convex_hull_intersection_gives_half_risk_without_identical_pair(self):
        kernel = [
            [1.0, 0.0],
            [0.0, 1.0],
            [0.5, 0.5],
            [0.25, 0.75],
        ]
        targets = [0, 0, 1, 1]
        self.assertFalse(any(kernel[left] == kernel[right] for left in (0, 1) for right in (2, 3)))
        geometric = geometric_binary_risk(kernel, targets)
        self.assertAlmostEqual(geometric["risk"], 0.5)
        self.assertAlmostEqual(geometric["l1_distance"], 0.0)


if __name__ == "__main__":
    unittest.main()
