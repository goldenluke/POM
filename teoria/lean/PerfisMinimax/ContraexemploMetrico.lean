import Mathlib

namespace PerfisMinimax

abbrev FourTarget := Fin 4

abbrev ProperMetricCenter :=
  {vertices : Finset FourTarget //
    2 ≤ vertices.card ∧ vertices.card ≤ 3}

/-- Pontos do contraexemplo: quatro alvos e um centro para cada par ou trio
de alvos. -/
inductive MetricCounterexamplePoint
  | target : FourTarget → MetricCounterexamplePoint
  | center : ProperMetricCenter → MetricCounterexamplePoint
  deriving DecidableEq

open MetricCounterexamplePoint

/-- Distância finita do contraexemplo à constante escalar: alvos distintos
e centros distintos ficam a distância um; um centro fica a distância meio
dos alvos que contém e um dos demais. -/
noncomputable def metricCounterexampleDistance
    (x y : MetricCounterexamplePoint) : ℝ := by
  classical
  exact if x = y then 0 else
    match x, y with
    | target _, target _ => 1
    | center vertices, target i => if i ∈ vertices.1 then 1 / 2 else 1
    | target i, center vertices => if i ∈ vertices.1 then 1 / 2 else 1
    | center _, center _ => 1

theorem metricCounterexampleDistance_self (x : MetricCounterexamplePoint) :
    metricCounterexampleDistance x x = 0 := by
  simp [metricCounterexampleDistance]

theorem metricCounterexampleDistance_symm
    (x y : MetricCounterexamplePoint) :
    metricCounterexampleDistance x y =
      metricCounterexampleDistance y x := by
  classical
  cases x <;> cases y <;>
    simp [metricCounterexampleDistance, eq_comm]

theorem metricCounterexampleDistance_nonneg
    (x y : MetricCounterexamplePoint) :
    0 ≤ metricCounterexampleDistance x y := by
  classical
  cases x <;> cases y <;>
    simp [metricCounterexampleDistance] <;> split_ifs <;> norm_num

theorem metricCounterexampleDistance_le_one
    (x y : MetricCounterexamplePoint) :
    metricCounterexampleDistance x y ≤ 1 := by
  classical
  cases x <;> cases y <;>
    simp [metricCounterexampleDistance] <;> split_ifs <;> norm_num

theorem metricCounterexampleDistance_half_le_of_ne
    (x y : MetricCounterexamplePoint) (hne : x ≠ y) :
    (1 / 2 : ℝ) ≤ metricCounterexampleDistance x y := by
  classical
  cases x <;> cases y <;>
    simp [metricCounterexampleDistance, hne] <;>
      (try split_ifs) <;> norm_num

theorem metricCounterexampleDistance_eq_zero_iff
    (x y : MetricCounterexamplePoint) :
    metricCounterexampleDistance x y = 0 ↔ x = y := by
  constructor
  · intro hzero
    by_contra hne
    have hhalf := metricCounterexampleDistance_half_le_of_ne x y hne
    linarith
  · rintro rfl
    exact metricCounterexampleDistance_self x

theorem metricCounterexampleDistance_triangle
    (x y z : MetricCounterexamplePoint) :
    metricCounterexampleDistance x z ≤
      metricCounterexampleDistance x y +
        metricCounterexampleDistance y z := by
  by_cases hxy : x = y
  · subst y
    rw [metricCounterexampleDistance_self]
    linarith [metricCounterexampleDistance_nonneg x z]
  by_cases hyz : y = z
  · subst z
    rw [metricCounterexampleDistance_self]
    linarith [metricCounterexampleDistance_nonneg x y]
  have hleft := metricCounterexampleDistance_le_one x z
  have hxyHalf := metricCounterexampleDistance_half_le_of_ne x y hxy
  have hyzHalf := metricCounterexampleDistance_half_le_of_ne y z hyz
  linarith

/-- Certificado explícito de que a função usada no contraexemplo é uma
métrica, escrito sem depender de uma instância global de `MetricSpace`. -/
theorem metricCounterexample_isMetric :
    (∀ x y, 0 ≤ metricCounterexampleDistance x y) ∧
    (∀ x y, metricCounterexampleDistance x y = 0 ↔ x = y) ∧
    (∀ x y, metricCounterexampleDistance x y =
      metricCounterexampleDistance y x) ∧
    ∀ x y z, metricCounterexampleDistance x z ≤
      metricCounterexampleDistance x y +
        metricCounterexampleDistance y z :=
  ⟨metricCounterexampleDistance_nonneg,
    metricCounterexampleDistance_eq_zero_iff,
    metricCounterexampleDistance_symm,
    metricCounterexampleDistance_triangle⟩

/-- Raio exato de uma família de alvos no espaço finito. -/
def HasExactMetricRadius (vertices : Finset FourTarget) (radius : ℝ) : Prop :=
  (∃ action : MetricCounterexamplePoint,
    ∀ i ∈ vertices,
      metricCounterexampleDistance action (target i) ≤ radius) ∧
  ∀ action : MetricCounterexamplePoint,
    ∃ i ∈ vertices,
      radius ≤ metricCounterexampleDistance action (target i)

theorem metricCounterexample_pair_or_triple_radius
    (vertices : Finset FourTarget)
    (hlower : 2 ≤ vertices.card) (hupper : vertices.card ≤ 3) :
    HasExactMetricRadius vertices (1 / 2) := by
  classical
  constructor
  · let centerData : ProperMetricCenter :=
      ⟨vertices, hlower, hupper⟩
    refine ⟨center centerData, ?_⟩
    intro i hi
    simp [metricCounterexampleDistance, centerData, hi]
  · intro action
    cases action with
    | target a =>
        obtain ⟨i, hi, hia⟩ :=
          Finset.exists_ne_of_one_lt_card (by omega : 1 < vertices.card) a
        refine ⟨i, hi, ?_⟩
        simp [metricCounterexampleDistance, Ne.symm hia]
        norm_num
    | center centerData =>
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < vertices.card)
        refine ⟨i, hi, ?_⟩
        apply metricCounterexampleDistance_half_le_of_ne
        intro h
        cases h

theorem metricCounterexample_full_radius :
    HasExactMetricRadius (Finset.univ : Finset FourTarget) 1 := by
  classical
  constructor
  · refine ⟨target 0, ?_⟩
    intro i hi
    exact metricCounterexampleDistance_le_one _ _
  · intro action
    cases action with
    | target a =>
        obtain ⟨i, hi, hia⟩ :=
          Finset.exists_ne_of_one_lt_card
            (by simp : 1 < (Finset.univ : Finset FourTarget).card) a
        refine ⟨i, hi, ?_⟩
        simp [metricCounterexampleDistance, Ne.symm hia]
    | center centerData =>
        have hcardStrict : centerData.1.card <
            (Finset.univ : Finset FourTarget).card := by
          have hcenter := centerData.2.2
          simp
          omega
        obtain ⟨i, hiuniv, hi⟩ :=
          Finset.exists_mem_not_mem_of_card_lt_card hcardStrict
        refine ⟨i, hiuniv, ?_⟩
        simp [metricCounterexampleDistance, hi]

/-- Contraexemplo formal à extensão irrestrita da constante escalar para
métricas gerais: pares e trios têm raio `1/2`, a família de quatro alvos tem
raio `1`, mas `1/2 < (2/3) * 1`. -/
theorem scalar_profile_constant_fails_for_general_metrics :
    (∀ vertices : Finset FourTarget,
      2 ≤ vertices.card → vertices.card ≤ 3 →
        HasExactMetricRadius vertices (1 / 2)) ∧
    HasExactMetricRadius (Finset.univ : Finset FourTarget) 1 ∧
    (1 / 2 : ℝ) < ((3 : ℝ) - 1) / (4 - 1) * 1 := by
  refine ⟨metricCounterexample_pair_or_triple_radius,
    metricCounterexample_full_radius, ?_⟩
  norm_num

end PerfisMinimax
