import Mathlib

namespace PerfisMinimax

/-! Núcleos algébricos de resultados estruturais adicionais. -/

/-- Monotonicidade até um experimento intermediário e estabilidade desse
intermediário implicam a cota direcional usada na deficiência. -/
theorem deficiency_directional_transfer
    (source garbled target error : ℝ)
    (hmono : source ≤ garbled)
    (hstable : |garbled - target| ≤ error) :
    source - target ≤ error := by
  have hup := (abs_le.mp hstable).2
  linarith

/-- Para a estrela binária perturbada, o risco de uma única folha fica
estritamente abaixo de 1/2 assim que a massa rara é positiva. -/
theorem perturbedStar_pair_lt_half (η : ℝ)
    (hη : 0 < η) (hη1 : η < 1) :
    (1 - η) / (2 - η) < (1 : ℝ) / 2 := by
  have hden : 0 < 2 - η := by linarith
  rw [div_lt_iff₀ hden]
  linarith

/-- Aritmética da construção ponderada que realiza (0,a,b) com três
históricos. -/
theorem threeHistory_weights (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hba : b ≤ 2 * a) :
    0 ≤ (3 * b - 2 * a) / 2 ∧
      (3 * b - 2 * a) / 2 ≤ 2 * a ∧
      (2 * a + 2 * ((3 * b - 2 * a) / 2)) / 3 = b := by
  constructor
  · linarith
  constructor
  · linarith
  · ring

/-- Identidade de limiar da redução de SUBSET SUM para intervenção privada. -/
theorem subsetSum_privateRisk_iff (A b x : ℝ)
    (hA : 0 < A) (hb : 0 < b) (hbA : b < A)
    (hx0 : 0 ≤ x) (hxA : x ≤ A) :
    (A - x) / (2 * A - x) ≤ (A - b) / (2 * A - b) ↔ b ≤ x := by
  have hdenx : 0 < 2 * A - x := by linarith
  have hdenb : 0 < 2 * A - b := by linarith
  rw [div_le_div_iff₀ hdenx hdenb]
  constructor <;> intro h <;> nlinarith

/-- Sob o orçamento x ≤ b, atingir o limiar residual equivale a soma exata. -/
theorem subsetSum_privateRisk_budget_iff (A b x : ℝ)
    (hA : 0 < A) (hb : 0 < b) (hbA : b < A)
    (hx0 : 0 ≤ x) (hxA : x ≤ A) (hbudget : x ≤ b) :
    (A - x) / (2 * A - x) ≤ (A - b) / (2 * A - b) ↔ x = b := by
  rw [subsetSum_privateRisk_iff A b x hA hb hbA hx0 hxA]
  exact ⟨fun h => le_antisymm hbudget h, fun h => h.ge⟩

end PerfisMinimax
