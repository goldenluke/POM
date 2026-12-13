import unittest
from fractions import Fraction as F
import json
from pathlib import Path

from src.pom import analyze_kernel, build_kernel
from src.independent_pom import verify_published_problem
from src.recoverability import oscillation_obstruction, pair_obstruction


class CoreTest(unittest.TestCase):
    def test_kernel_rows_sum_to_one(self):
        kernel, states = build_kernel([[1, 2, None], [2, 2, 3]])
        self.assertTrue(states)
        self.assertTrue(all(sum(row, F(0)) == 1 for row in kernel))

    def test_kernel_is_finite(self):
        kernel, states = build_kernel([[1, 2, None]])
        self.assertEqual(len(kernel[0]), len(states))
        self.assertLessEqual(len(states), 64)

    def test_minimax_and_oscillation_are_distinct_and_monotone(self):
        matrix = [[0.0], [1.0]]
        targets = [0.0, 4.0]
        identifiers = [10, 20]
        e_values = [pair_obstruction(matrix, targets, identifiers, L)["E_L"] for L in (0.0, 1.0, 4.0)]
        omega_values = [oscillation_obstruction(matrix, targets, identifiers, radius)["omega"] for radius in (0.0, 1.0, 4.0)]
        self.assertEqual(e_values, [2.0, 1.5, 0.0])
        self.assertEqual(omega_values, [0.0, 4.0, 4.0])
        self.assertTrue(all(a >= b for a, b in zip(e_values, e_values[1:])))
        self.assertTrue(all(a <= b for a, b in zip(omega_values, omega_values[1:])))

    def test_exhaustive_profile_has_all_nonempty_subsets(self):
        config = {"pom_kernel": {"mask_probability": "1/5", "noise_probability": "1/10", "target_scale": "1"}}
        rows, states = build_kernel([[1], [2], [3]])
        result = analyze_kernel(rows, [1.0, 2.0, 3.0], [101, 102, 103], config, exhaustive_profile=True)
        self.assertEqual(result["profile_subproblem"]["subset_count"], 7)
        self.assertTrue(result["profile_subproblem"]["exhaustive"])

    def test_materialized_main_results_are_certified(self):
        path = Path(__file__).parents[1] / "results" / "results.json"
        if not path.exists():
            self.skipTest("main.py ainda não foi executado")
        result = json.loads(path.read_text(encoding="utf-8"))
        self.assertEqual(result["pom"]["profile_subproblem"]["subset_count"], 255)
        self.assertEqual(result["pom"]["profile_subproblem"]["expected_subset_count"], 255)
        self.assertEqual(result["pom_certificate"]["status"], "conforme")
        for target in ("G0", "G1", "G4", "G5"):
            for analysis in result["recoverability_by_target"][target].values():
                self.assertTrue(analysis["monotonicity"]["E_L_nonincreasing"])
                self.assertTrue(analysis["monotonicity"]["omega_nondecreasing"])

    def test_positive_pom_artifact_is_independently_verified(self):
        path = Path(__file__).parents[1] / "results" / "pom_positive_kernel.json"
        if not path.exists():
            self.skipTest("main.py ainda não publicou o cenário positivo")
        result = verify_published_problem(path)
        self.assertEqual(result["status"], "conforme")
        self.assertEqual(result["subset_count"], 255)
        self.assertEqual(
            result["minimal_collective_subset"]["subset_identifiers"],
            [34617352, 35009126, 35026312, 35128235, 35258379],
        )
        self.assertEqual(result["excess_exact"], "59309/33520000")

    def test_sensitivity_protocol_covers_declared_axes(self):
        path = Path(__file__).parents[1] / "results" / "results.json"
        if not path.exists():
            self.skipTest("main.py ainda não foi executado")
        result = json.loads(path.read_text(encoding="utf-8"))
        scenarios = result["pom_sensitivity"]["scenarios"]
        self.assertEqual(len(scenarios), 21)
        names = {row["name"] for row in scenarios}
        self.assertTrue({"historicos_quatro", "historicos_seis", "alvo_G0_retrospectivo", "alvo_G4_prospectivo", "alvo_G5_prospectivo"} <= names)
        self.assertTrue({"dim_creatinina", "dim_creatinina_bun", "dominio_bun", "dominio_diurese", "escala_heterogenea"} <= names)
        self.assertEqual(sum(row["collective_status"] == "collective_excess_certified" for row in scenarios), 1)
        self.assertTrue(all(row["state_count"] > 0 for row in scenarios))
