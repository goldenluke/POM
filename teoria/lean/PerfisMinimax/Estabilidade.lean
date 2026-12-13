import Mathlib

namespace PerfisMinimax

/-- Proposição 7.28, etapa quantitativa após estabelecer as duas cotas TV. -/
theorem deficit_perturbation (S O S' O' δ : ℝ)
    (hS : |S - S'| ≤ δ) (hO : |O - O'| ≤ δ) :
    |(S - O) - (S' - O')| ≤ 2 * δ := by
  rcases abs_le.mp hS with ⟨hS1, hS2⟩
  rcases abs_le.mp hO with ⟨hO1, hO2⟩
  apply abs_le.mpr
  constructor <;> linarith

theorem tolerance_transfer (S O S' O' δ ε : ℝ)
    (hS : |S - S'| ≤ δ) (hO : |O - O'| ≤ δ)
    (h : S - O ≤ ε) : S' - O' ≤ ε + 2 * δ := by
  have ht := abs_le.mp (deficit_perturbation S O S' O' δ hS hO)
  linarith [ht.1]

/-- Se cada funcional de risco muda no máximo `r`, o excesso coletivo,
diferença entre o risco global e o risco de auditoria, muda no máximo `2r`.
Este é o passo abstrato usado depois da cota em variação total dos kernels. -/
theorem collective_excess_stability (S O S' O' r : ℝ)
    (hS : |S - S'| ≤ r) (hO : |O - O'| ≤ r) :
    |(S - O) - (S' - O')| ≤ 2 * r := by
  exact deficit_perturbation S O S' O' r hS hO

/-- Um certificado positivo sobrevive à perturbação quando sua margem excede
duas vezes o raio de estabilidade de cada risco. -/
theorem collective_certificate_transfer (S O S' O' r : ℝ)
    (hS : |S - S'| ≤ r) (hO : |O - O'| ≤ r)
    (hmargin : 2 * r < S - O) : 0 < S' - O' := by
  have h := abs_le.mp (collective_excess_stability S O S' O' r hS hO)
  linarith [h.1]

/-- A ordem crítica é preservada quando todos os níveis anteriores ficam abaixo
do risco global por uma margem superior a `2r`. -/
theorem critical_order_margin_transfer (Pk S Pk' S' r : ℝ)
    (hP : |Pk - Pk'| ≤ r) (hS : |S - S'| ≤ r)
    (hmargin : Pk + 2 * r < S) : Pk' < S' := by
  rcases abs_le.mp hP with ⟨_, hPup⟩
  rcases abs_le.mp hS with ⟨hSlow, _⟩
  linarith

/-- Proposição 7.29, etapa de normalização do prior truncado. -/
theorem trimmed_bound (L removed retained α M : ℝ)
    (hα : 0 < α) (hL : L ≤ retained + removed)
    (hM : retained ≤ α * M) (h0 : 0 ≤ M) :
    max 0 ((L - removed) / α) ≤ M := by
  apply max_le h0
  apply (div_le_iff₀ hα).2
  linarith

end PerfisMinimax
