import json
import unittest
from pathlib import Path

from src.dictionary import validate_config
from src.io import verify_published_hashes


class DatasetIntegrityTest(unittest.TestCase):
    def setUp(self):
        self.project = Path(__file__).resolve().parents[1]
        self.root = self.project.parent / "mimic_iv_demo" / "mimic-iv-clinical-database-demo-2.2"
        self.config = json.loads((self.project / "config" / "analysis.json").read_text(encoding="utf-8"))

    def test_official_hash_manifest(self):
        result = verify_published_hashes(self.root)
        self.assertTrue(result["pass"], result["failures"])
        self.assertGreaterEqual(result["checked"], 30)

    def test_dictionary_itemids(self):
        result = validate_config(self.root, self.config)
        self.assertTrue(result["pass"], result["failures"])
        self.assertEqual(len(result["failures"]), 0)
