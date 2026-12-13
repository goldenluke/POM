import Mathlib

/- Lemas escalares compilados no ambiente Lean 4.19/Mathlib fixado. -/
namespace PerfisMinimax

theorem fiber_lower (x y a e : ℝ)
    (hx : |x - a| ≤ e) (hy : |y - a| ≤ e) : |x - y| ≤ 2 * e := by
  calc
    |x - y| = |(x - a) + (a - y)| := by congr 1; ring
    _ ≤ |x - a| + |a - y| := abs_add_le _ _
    _ ≤ 2 * e := by rw [abs_sub_comm a y]; linarith

theorem star_lower (w e : ℝ) (hw : 0 ≤ w)
    (h : w * (1 - e) ≤ e) : w / (1 + w) ≤ e := by
  apply (div_le_iff₀ (by linarith : 0 < 1 + w)).2
  nlinarith

end PerfisMinimax
