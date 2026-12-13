from __future__ import annotations

import unittest
from fractions import Fraction as F

from pom_audit.star_bridge import (
    audit_star_bridge,
    kernel_stability_bound,
    project_kernel_to_star,
    total_variation,
)


class StarBridgeTests(unittest.TestCase):
    def setUp(self) -> None:
        self.star = [
            [F(1, 2), F(1, 3), F(1, 6)],
            [F(1), F(0), F(0)],
            [F(0), F(1), F(0)],
            [F(0), F(0), F(1)],
        ]
        self.targets = [F(0), F(1), F(-2), F(3)]

    def test_total_variation(self) -> None:
        self.assertEqual(total_variation([F(3, 4), F(1, 4)], [F(1, 2), F(1, 2)]), F(1, 4))

    def test_exact_star_is_recognized_by_constructive_projection(self) -> None:
        projection = project_kernel_to_star(self.star)
        self.assertEqual(projection["center_index"], 0)
        self.assertEqual(projection["max_total_variation"], 0)
        self.assertEqual(projection["kernel"], self.star)

    def test_formula_matches_general_solver_and_bound(self) -> None:
        audit = audit_star_bridge(self.star, self.targets)
        self.assertTrue(audit["formula_matches_general_solver"])
        self.assertTrue(audit["stability"]["bound_verified"])
        self.assertEqual(audit["stability"]["risk_radius"], "0")
        self.assertEqual(audit["stability"]["subsets_checked"], 15)

    def test_stability_radius_uses_rowwise_tv_and_target_diameter(self) -> None:
        perturbed = [row[:] for row in self.star]
        perturbed[1] = [F(9, 10), F(1, 10), F(0)]
        bound = kernel_stability_bound(perturbed, self.star, self.targets)
        self.assertEqual(bound["epsilon"], F(1, 10))
        self.assertEqual(bound["target_diameter"], F(5))
        self.assertEqual(bound["risk_radius"], F(1, 2))
        self.assertEqual(bound["collective_excess_radius"], F(1))

    def test_insufficient_center_support_falls_back_to_largest_subfamily(self) -> None:
        kernel = [
            [F(1, 2), F(1, 2), F(0)],
            [F(1), F(0), F(0)],
            [F(0), F(1), F(0)],
            [F(1, 2), F(1, 2), F(0)],
        ]
        audit = audit_star_bridge(kernel, [F(0), F(1), F(2), F(3)])
        self.assertFalse(audit["projection"]["full_family"])
        self.assertEqual(len(audit["projection"]["original_indices"]), 3)
        self.assertTrue(audit["formula_matches_general_solver"])
        self.assertTrue(audit["stability"]["bound_verified"])


if __name__ == "__main__":
    unittest.main()
