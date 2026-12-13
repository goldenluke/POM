import Mathlib

/- O modelo abaixo é a estrela reduzida às folhas selecionadas, pois
   saídas sem folha selecionada podem receber ação zero. -/
namespace PerfisMinimax

noncomputable def nearestZero (b t : ℝ) : ℝ :=
  if 0 ≤ b then max 0 (b - t) else -(max 0 (-b - t))

theorem nearestZero_abs (b t : ℝ) :
    |nearestZero b t| = max 0 (|b| - t) := by
  by_cases h : 0 ≤ b
  · simp [nearestZero, h, abs_of_nonneg h, abs_of_nonneg (le_max_left 0 (b - t))]
  · have hn : b ≤ 0 := le_of_not_ge h
    simp [nearestZero, h, abs_of_nonpos hn, abs_of_nonneg (le_max_left 0 (-b - t))]

theorem nearestZero_error (b t : ℝ) (ht : 0 ≤ t) :
    |nearestZero b t - b| ≤ t := by
  apply abs_le.mpr
  by_cases h : 0 ≤ b
  · rw [nearestZero, if_pos h]
    by_cases h' : 0 ≤ b - t
    · rw [max_eq_right h']; constructor <;> linarith
    · rw [max_eq_left (le_of_not_ge h')]; constructor <;> linarith
  · rw [nearestZero, if_neg h]
    by_cases h' : 0 ≤ -b - t
    · rw [max_eq_right h']; constructor <;> linarith
    · rw [max_eq_left (le_of_not_ge h')]; constructor <;> linarith

theorem nearestZero_lower (a b t : ℝ) (h : |a - b| ≤ t) :
    max 0 (|b| - t) ≤ |a| := by
  have hh : |b| ≤ |a| + |a - b| := by
    calc
      |b| = |a + (b - a)| := by congr 1; ring
      _ ≤ |a| + |b - a| := abs_add_le _ _
      _ = |a| + |a - b| := by rw [abs_sub_comm b a]
  exact max_le (abs_nonneg a) (by linarith)

/-- Redução exata do problema de viabilidade a uma soma de partes positivas;
    não pressupõe minimax nem dualidade. -/
theorem star_feasible_iff {ι : Type*} (J : Finset ι)
    (w b s : ι → ℝ) (s0 e : ℝ)
    (he : 0 ≤ e) (hw : ∀ j ∈ J, 0 ≤ w j) (hs : ∀ j ∈ J, 0 ≤ s j) :
    (∃ a : ι → ℝ, (∀ j ∈ J, |a j - b j| ≤ e * s j) ∧
      (∑ j ∈ J, w j * |a j|) ≤ e * s0) ↔
    (∑ j ∈ J, w j * max 0 (|b j| - e * s j)) ≤ e * s0 := by
  constructor
  · rintro ⟨a, ha, hc⟩
    apply le_trans _ hc
    exact Finset.sum_le_sum (fun j hj =>
      mul_le_mul_of_nonneg_left (nearestZero_lower (a j) (b j) (e * s j) (ha j hj)) (hw j hj))
  · intro h
    refine ⟨fun j => nearestZero (b j) (e * s j), ?_, ?_⟩
    · intro j hj
      exact nearestZero_error _ _ (mul_nonneg he (hs j hj))
    · simpa only [nearestZero_abs] using h

/-- Conversão algébrica da desigualdade de uma subfamília em sua razão. -/
theorem ratio_iff (N V s0 e : ℝ) (hs : 0 < s0 + V) :
    N / (s0 + V) ≤ e ↔ N - e * V ≤ e * s0 := by
  rw [div_le_iff₀ hs]
  constructor <;> intro h <;> nlinarith

/-- Lema usado na média de razões, sem divisão por denominador nulo. -/
theorem average_ratio_bound {ι : Type*} (J : Finset ι)
    (N D : ι → ℝ) (c : ℝ)
    (hD : ∀ j ∈ J, 0 < D j) (h : ∀ j ∈ J, N j / D j ≤ c)
    (hS : 0 < ∑ j ∈ J, D j) :
    (∑ j ∈ J, N j) / (∑ j ∈ J, D j) ≤ c := by
  apply (div_le_iff₀ hS).2
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j hj => (div_le_iff₀ (hD j hj)).1 (h j hj))

/-- Contraexemplo racional de 7.25: desigualdade estrita exata. -/
theorem counterexample_ratio : ((3 : ℚ) / 23) / (1 / 21) > 5 / 2 := by
  norm_num

theorem counterexample_values :
    ((3 : ℚ) / 20) / (1 + 3 / 20) = 3 / 23 ∧
    ((1 : ℚ) / 20) / (1 + 1 / 20) = 1 / 21 := by
  norm_num

end PerfisMinimax
