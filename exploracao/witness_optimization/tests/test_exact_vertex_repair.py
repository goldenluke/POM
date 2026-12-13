from fractions import Fraction as F

from exact_vertex_repair import repair_exact_minimax_vertex


def test_joint_vertex_repair_closes_cycle_certificate_exactly() -> None:
    kernel = [
        [F(1, 2), F(1, 2), F(0)],
        [F(1, 2), F(0), F(1, 2)],
        [F(0), F(1, 2), F(1, 2)],
    ]
    targets = [F(0), F(0), F(1)]
    proposal = {
        "decoder": [F(0), F(666666666667, 10**12), F(666666666667, 10**12)],
        "prior": [F(333333333333, 10**12), F(333333333334, 10**12), F(333333333333, 10**12)],
    }

    repaired = repair_exact_minimax_vertex(kernel, targets, None, proposal)

    assert repaired is not None
    assert repaired["optimal"]
    assert repaired["gap"] == 0
    assert repaired["lower"] == F(1, 3)
    assert repaired["decoder"] == [F(0), F(2, 3), F(2, 3)]
    assert repaired["prior"] == [F(1, 3)] * 3
