import Mathlib
import POM.KernelAnalitico

namespace PerfisMinimax

/-! Núcleo algébrico das extensões construtivas. -/

noncomputable def profileCoefficient (k m : ℕ) : ℝ :=
  ((k : ℝ) - 1) / ((m : ℝ) - 1)

noncomputable def metricProfileCoefficient (k m : ℕ) : ℝ :=
  profileCoefficient k m / 2

theorem profileCoefficient_step (k h : ℕ) (hk : 2 ≤ k) (hkh : k < h) :
    (((h : ℝ) - 2) / ((h : ℝ) - 1)) * profileCoefficient k (h - 1) =
      profileCoefficient k h := by
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast (hk.trans (Nat.le_of_lt hkh))
  have hden1 : (h : ℝ) - 1 ≠ 0 := by linarith
  have hden2 : (h : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < h := by exact_mod_cast (lt_of_le_of_lt hk hkh)
    linarith
  have hcast : (((h - 1 : ℕ) : ℝ) - 1) = (h : ℝ) - 2 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by omega : h ≠ 0))]
    push_cast
    ring
  unfold profileCoefficient
  rw [hcast]
  field_simp [hden1, hden2]
  ring

theorem exists_weighted_ratio_ge {ι : Type*} (S : Finset ι)
    (value weight : ι → ℝ) (hS : S.Nonempty)
    (hweight : ∀ i ∈ S, 0 < weight i) :
    ∃ i ∈ S,
      (∑ j ∈ S, value j) / (∑ j ∈ S, weight j) ≤ value i / weight i := by
  classical
  have hsumWeight : 0 < ∑ j ∈ S, weight j :=
    Finset.sum_pos hweight hS
  by_contra hnone
  push_neg at hnone
  have hterm : ∀ i ∈ S,
      value i < ((∑ j ∈ S, value j) / (∑ j ∈ S, weight j)) * weight i := by
    intro i hi
    exact (div_lt_iff₀ (hweight i hi)).mp (hnone i hi)
  have hstrict :
      (∑ i ∈ S, value i) <
        ∑ i ∈ S,
          ((∑ j ∈ S, value j) / (∑ j ∈ S, weight j)) * weight i := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact (hterm i hi).le
    · rcases hS with ⟨i, hi⟩
      exact ⟨i, hi, hterm i hi⟩
  rw [← Finset.mul_sum] at hstrict
  have hcancel :
      ((∑ j ∈ S, value j) / (∑ j ∈ S, weight j)) *
          (∑ j ∈ S, weight j) = ∑ j ∈ S, value j := by
    exact div_mul_cancel₀ _ (ne_of_gt hsumWeight)
  rw [hcancel] at hstrict
  exact (lt_irrefl _ hstrict)

/-- Passo abstrato da compressão de prior: a identidade de decomposição
pareada entra pela hipótese sobre a soma dos valores após remoção. -/
theorem prior_compression_step {ι : Type*} (S : Finset ι)
    (bayes removedMass : ι → ℝ) (B : ℝ)
    (hcard : 2 < S.card)
    (hmass : ∀ i ∈ S, 0 < removedMass i)
    (hsumMass : (∑ i ∈ S, removedMass i) = (S.card : ℝ) - 1)
    (hsumBayes : ((S.card : ℝ) - 2) * B ≤ ∑ i ∈ S, bayes i) :
    ∃ i ∈ S,
      (((S.card : ℝ) - 2) / ((S.card : ℝ) - 1)) * B ≤
        bayes i / removedMass i := by
  have hcardR : (2 : ℝ) < S.card := by exact_mod_cast hcard
  have hden : 0 < (S.card : ℝ) - 1 := by linarith
  have haverage :
      (((S.card : ℝ) - 2) / ((S.card : ℝ) - 1)) * B ≤
        (∑ i ∈ S, bayes i) / (∑ i ∈ S, removedMass i) := by
    rw [hsumMass]
    apply (le_div_iff₀ hden).2
    calc
      (((S.card : ℝ) - 2) / ((S.card : ℝ) - 1)) * B *
          ((S.card : ℝ) - 1) = ((S.card : ℝ) - 2) * B := by
        field_simp [ne_of_gt hden]
      _ ≤ ∑ i ∈ S, bayes i := hsumBayes
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases exists_weighted_ratio_ge S bayes removedMass
      hS hmass with ⟨i, hi, hiratio⟩
  exact ⟨i, hi, haverage.trans hiratio⟩

theorem weightedAbs_scale {ι : Type*} [Fintype ι]
    (weight target : ι → ℝ) (x coefficient : ℝ) :
    POM.weightedAbs (fun i => coefficient * weight i) target x =
      coefficient * POM.weightedAbs weight target x := by
  classical
  unfold POM.weightedAbs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Duas colunas com vetores de pesos proporcionais podem ser fundidas sem
alterar sua perda Bayes conjunta quando usam a mesma ação. -/
theorem proportional_column_fusion {ι : Type*} [Fintype ι]
    (weight target : ι → ℝ) (x α β : ℝ) :
    POM.weightedAbs (fun i => α * weight i) target x +
        POM.weightedAbs (fun i => β * weight i) target x =
      POM.weightedAbs (fun i => (α + β) * weight i) target x := by
  rw [weightedAbs_scale, weightedAbs_scale, weightedAbs_scale]
  ring

/-- A fusão também preserva o mínimo: ações separadas não podem melhorar a
soma, e a ação minimizante comum atinge exatamente o mesmo valor. -/
theorem proportional_column_minimum {ι : Type*} [Fintype ι]
    (weight target : ι → ℝ) (minimum minimizer α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hlower : ∀ x, minimum ≤ POM.weightedAbs weight target x)
    (hattain : POM.weightedAbs weight target minimizer = minimum) :
    (∀ x y,
      (α + β) * minimum ≤
        POM.weightedAbs (fun i => α * weight i) target x +
          POM.weightedAbs (fun i => β * weight i) target y) ∧
    POM.weightedAbs (fun i => (α + β) * weight i) target minimizer =
      (α + β) * minimum := by
  constructor
  · intro x y
    rw [weightedAbs_scale, weightedAbs_scale]
    have hx := mul_le_mul_of_nonneg_left (hlower x) hα
    have hy := mul_le_mul_of_nonneg_left (hlower y) hβ
    linarith
  · rw [weightedAbs_scale, hattain]

/-- Uma constante escalar válida coordenada a coordenada permanece válida
para a perda separável obtida por soma. -/
theorem separable_sum_coefficient {δ : Type*} (D : Finset δ)
    (small large : δ → ℝ) (coefficient : ℝ)
    (hcoordinate : ∀ d ∈ D, small d ≤ coefficient * large d) :
    (∑ d ∈ D, small d) ≤ coefficient * ∑ d ∈ D, large d := by
  calc
    (∑ d ∈ D, small d) ≤ ∑ d ∈ D, coefficient * large d :=
      Finset.sum_le_sum hcoordinate
    _ = coefficient * ∑ d ∈ D, large d := by rw [Finset.mul_sum]

noncomputable def metricPairValue {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (distance : ι → ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, weight i * weight j * distance i j

/-- A desigualdade triangular agregada fornece a cota pareada inferior. -/
theorem metricPairValue_le_actionLoss {ι : Type*} [Fintype ι]
    (weight loss : ι → ℝ) (distance : ι → ι → ℝ)
    (hweight : ∀ i, 0 ≤ weight i)
    (hsum : ∑ i, weight i = 1)
    (htriangle : ∀ i j, distance i j ≤ loss i + loss j) :
    metricPairValue weight distance ≤ ∑ i, weight i * loss i := by
  classical
  have hdouble :
      (∑ i, ∑ j, weight i * weight j * distance i j) ≤
        ∑ i, ∑ j, weight i * weight j * (loss i + loss j) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (htriangle i j)
      (mul_nonneg (hweight i) (hweight j))
  have hidentity :
      (∑ i, ∑ j, weight i * weight j * (loss i + loss j)) =
        2 * ∑ i, weight i * loss i := by
    have hfirst :
        (∑ i, ∑ j, weight i * weight j * loss i) =
          ∑ i, weight i * loss i := by
      calc
        (∑ i, ∑ j, weight i * weight j * loss i) =
            ∑ i, (weight i * loss i) * ∑ j, weight j := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = ∑ i, weight i * loss i := by rw [hsum]; simp
    have hsecond :
        (∑ i, ∑ j, weight i * weight j * loss j) =
          ∑ i, weight i * loss i := by
      calc
        (∑ i, ∑ j, weight i * weight j * loss j) =
            ∑ i, weight i * ∑ j, weight j * loss j := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = (∑ i, weight i) * ∑ j, weight j * loss j := by
          rw [Finset.sum_mul]
        _ = ∑ i, weight i * loss i := by rw [hsum]; simp
    calc
      (∑ i, ∑ j, weight i * weight j * (loss i + loss j)) =
          (∑ i, ∑ j, weight i * weight j * loss i) +
            (∑ i, ∑ j, weight i * weight j * loss j) := by
        simp_rw [mul_add]
        simp only [Finset.sum_add_distrib]
      _ = 2 * ∑ i, weight i * loss i := by rw [hfirst, hsecond]; ring
  unfold metricPairValue
  rw [hidentity] at hdouble
  linarith

/-- Escolher um alvo aleatório segundo o próprio prior tem perda esperada
igual a duas vezes o valor pareado. -/
theorem metricPair_randomized_identity {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (distance : ι → ι → ℝ) :
    (∑ i, weight i * ∑ j, weight j * distance i j) =
      2 * metricPairValue weight distance := by
  unfold metricPairValue
  simp_rw [Finset.mul_sum]
  ring

/-- Métrica equilateral finita usada para demonstrar a optimalidade da
constante pareada. -/
noncomputable def equilateralDistance {ι : Type*} [DecidableEq ι]
    (i j : ι) : ℝ := if i = j then 0 else 1

/-- Sob pesos uniformes na métrica equilateral, toda ação escolhida entre os
próprios pontos possui a mesma perda `(s-1)/s`. -/
theorem equilateral_uniform_actionLoss {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (action : ι) :
    (∑ i, ((Fintype.card ι : ℝ)⁻¹) *
        equilateralDistance action i) =
      ((Fintype.card ι : ℝ) - 1) / Fintype.card ι := by
  classical
  let cardinal : ℕ := Fintype.card ι
  let coefficient : ℝ := (cardinal : ℝ)⁻¹
  have hcardPositive : 0 < (cardinal : ℝ) := by
    exact_mod_cast (show 0 < cardinal by dsimp [cardinal]; omega)
  have hsumIte :
      (∑ i : ι, if i = action then 0 else coefficient) =
        ((cardinal : ℝ) - 1) * coefficient := by
    calc
      (∑ i : ι, if i = action then 0 else coefficient) =
          ∑ i : ι,
            (coefficient - if i = action then coefficient else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : i = action <;> simp [h]
      _ = (∑ _i : ι, coefficient) -
          ∑ i : ι, if i = action then coefficient else 0 := by
        rw [Finset.sum_sub_distrib]
      _ = (cardinal : ℝ) * coefficient - coefficient := by
        have hsingle :
            (∑ i : ι, if i = action then coefficient else 0) =
              coefficient := by
          simpa using Finset.sum_ite_eq'
            (Finset.univ : Finset ι) action (fun _ => coefficient)
        rw [Finset.sum_const, nsmul_eq_mul, hsingle]
        rfl
      _ = ((cardinal : ℝ) - 1) * coefficient := by ring
  calc
    (∑ i, ((Fintype.card ι : ℝ)⁻¹) *
        equilateralDistance action i) =
        ∑ i : ι, if i = action then 0 else coefficient := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i = action
      · subst i
        simp [equilateralDistance, coefficient, cardinal]
      · simp [equilateralDistance, h, Ne.symm h,
          coefficient, cardinal]
    _ = ((cardinal : ℝ) - 1) * coefficient := hsumIte
    _ = ((Fintype.card ι : ℝ) - 1) / Fintype.card ι := by
      dsimp [coefficient, cardinal]
      rw [div_eq_mul_inv]

/-- No exemplo equilateral uniforme, o funcional pareado é exatamente
metade da perda Bayes mínima. -/
theorem equilateral_metricPair_exact {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) :
    metricPairValue
        (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
        equilateralDistance =
      (1 / 2 : ℝ) *
        (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) := by
  classical
  let coefficient : ℝ := (Fintype.card ι : ℝ)⁻¹
  let actionLoss : ℝ :=
    ((Fintype.card ι : ℝ) - 1) / Fintype.card ι
  have hcardPositive : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card ι by omega)
  have hcoefficientSum : (∑ _i : ι, coefficient) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    dsimp [coefficient]
    exact mul_inv_cancel₀ (ne_of_gt hcardPositive)
  have hrandomized := metricPair_randomized_identity
    (fun _ : ι => coefficient) equilateralDistance
  have hleft :
      (∑ i : ι, coefficient *
        ∑ j : ι, coefficient * equilateralDistance i j) =
        actionLoss := by
    have hinner : ∀ i : ι,
        (∑ j : ι, coefficient * equilateralDistance i j) =
          actionLoss := by
      intro i
      dsimp [coefficient, actionLoss]
      exact equilateral_uniform_actionLoss hcard i
    simp_rw [hinner]
    rw [← Finset.sum_mul, hcoefficientSum, one_mul]
  rw [hleft] at hrandomized
  dsimp [coefficient, actionLoss] at hrandomized ⊢
  linarith

/-- Optimalidade da constante métrica pareada: para todo tamanho finito
`s ≥ 2`, o exemplo equilateral satisfaz `P = c/2`; portanto nenhum fator
universal maior que `1/2` pode substituir o sanduíche pareado. -/
theorem metric_paired_constant_one_half_sharp {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) :
    (∀ action : ι,
      (∑ i, ((Fintype.card ι : ℝ)⁻¹) *
        equilateralDistance action i) =
        ((Fintype.card ι : ℝ) - 1) / Fintype.card ι) ∧
    metricPairValue
        (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
        equilateralDistance =
      (1 / 2 : ℝ) *
        (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) := by
  exact ⟨equilateral_uniform_actionLoss hcard,
    equilateral_metricPair_exact hcard⟩

def privateRisk (selected : Finset (Fin 2)) : ℚ :=
  if selected = Finset.univ then 0 else 1 / 2

def privateBenefit (selected : Finset (Fin 2)) : ℚ :=
  privateRisk ∅ - privateRisk selected

/-- Contraexemplo exato: cada intervenção isolada tem benefício zero, mas o
par tem benefício estritamente positivo. -/
theorem privateBenefit_not_submodular :
    privateBenefit ({0} : Finset (Fin 2)) +
        privateBenefit ({1} : Finset (Fin 2)) <
      privateBenefit Finset.univ + privateBenefit ∅ := by
  have hzero : ¬ ∀ a : Fin 2, a = 0 := by
    intro h
    have := h 1
    norm_num at this
  have hone : ¬ ∀ a : Fin 2, a = 1 := by
    intro h
    have := h 0
    norm_num at this
  norm_num [privateBenefit, privateRisk, Finset.ext_iff, hzero, hone]

/-- Validade algébrica de cada corte gerado por um certificado dual. -/
theorem intervention_cut_valid (bayesValue removedValue residual threshold : ℝ)
    (hdecompose : residual = bayesValue - removedValue)
    (hfeasible : residual ≤ threshold) :
    bayesValue - threshold ≤ removedValue := by
  linarith

/-- Identidade do limiar usado na redução parametrizada a partir de clique. -/
theorem clique_threshold_identity (k : ℕ) (hk : 2 ≤ k) :
    ((k.choose 2 : ℚ) / ((k : ℚ) + k.choose 2)) =
      ((k : ℚ) - 1) / ((k : ℚ) + 1) := by
  rw [Nat.cast_choose_two]
  have hkQ : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have hdenRight : (k : ℚ) + 1 ≠ 0 := by linarith
  have hdenLeft :
      (k : ℚ) + (k : ℚ) * ((k : ℚ) - 1) / 2 ≠ 0 := by
    nlinarith
  apply (div_eq_div_iff hdenLeft hdenRight).2
  ring

end PerfisMinimax
