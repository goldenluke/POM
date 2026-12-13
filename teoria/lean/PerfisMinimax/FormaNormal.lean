import PerfisMinimax.Perfil

namespace PerfisMinimax

/-!
  Forma normal do perfil de uma estrela heterogênea.

  A massa efetiva da folha j é q j = w j * s j e seu contraste
  relativo é rho j = |b j| / s j. O resultado separa essas duas
  quantidades sem alterar a razão original.
-/

theorem starRatio_normal_form {ι : Type*} (w b : ι → ℝ)
    (s0 : ℝ) (s : ι → ℝ) (T : Finset ι)
    (hs : ∀ j, 0 < s j) :
    starRatio w b s0 s T =
      (∑ j ∈ T, (w j * s j) * (|b j| / s j)) /
        (s0 + ∑ j ∈ T, w j * s j) := by
  unfold starRatio
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  field_simp [ne_of_gt (hs j)]; ring

theorem starRatio_marginal {ι : Type*} [DecidableEq ι] (w b : ι → ℝ)
    (s0 : ℝ) (s : ι → ℝ) (T : Finset ι) (j : ι)
    (hj : j ∉ T) (hs0 : 0 < s0)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 < s i) :
    starRatio w b s0 s (insert j T) - starRatio w b s0 s T =
      (w j * s j) *
        (|b j| / s j - starRatio w b s0 s T) /
          (s0 + ∑ i ∈ T, w i * s i + w j * s j) := by
  rw [starRatio_normal_form w b s0 s (insert j T) hs,
    starRatio_normal_form w b s0 s T hs]
  simp [Finset.sum_insert, hj]
  have hT : 0 ≤ ∑ i ∈ T, w i * s i := by
    exact Finset.sum_nonneg fun i hi =>
      mul_nonneg (hw i) (le_of_lt (hs i))
  have hq : 0 ≤ w j * s j :=
    mul_nonneg (hw j) (le_of_lt (hs j))
  have hdenT : 0 < s0 + ∑ i ∈ T, w i * s i := by
    linarith
  have hdenInsert :
      0 < s0 + ∑ i ∈ T, w i * s i + w j * s j := by
    linarith
  have hdenInsert' :
      0 < s0 + w j * s j + ∑ i ∈ T, w i * s i := by
    linarith
  field_simp [ne_of_gt hdenT, ne_of_gt hdenInsert,
    ne_of_gt hdenInsert',
    ne_of_gt (hs j)]; ring

end PerfisMinimax
