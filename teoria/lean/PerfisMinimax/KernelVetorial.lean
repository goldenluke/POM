import PerfisMinimax.ConstrucaoVetorial
import POM.KernelAnalitico

namespace PerfisMinimax

/-!
Montagem probabilística global da construção vetorial. Uma normalização
explícita substitui a escolha informal de uma constante suficientemente
grande e as massas residuais são colocadas em saídas privadas.
-/

/-- Alfabeto da construção: uma saída compartilhada por hiperaresta e uma
saída privada por histórico. -/
abbrev VectorHyperOutput {ι : Type*}
    (hyperedges : Finset (Finset ι)) := Sum hyperedges ι

/-- Massa compartilhada antes da normalização global. -/
noncomputable def lagrangeHyperedgeBaseMass {ι : Type*} [DecidableEq ι]
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ)
    (hyperedge : Finset ι) (i : ι) : ℝ :=
  if i ∈ hyperedge then
    hyperedgeWeight hyperedge *
      |Lagrange.nodalWeight hyperedge node i| / vertexWeight i
  else 0

/-- Massa bruta incidente em um histórico. -/
noncomputable def lagrangeIncidentBaseMass {ι : Type*} [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ)
    (i : ι) : ℝ :=
  ∑ hyperedge : hyperedges,
    lagrangeHyperedgeBaseMass
      hyperedgeWeight vertexWeight node hyperedge.val i

/-- Massa bruta total; domina cada massa incidente. -/
noncomputable def lagrangeTotalBaseMass {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ) : ℝ :=
  ∑ hyperedge : hyperedges, ∑ i,
    lagrangeHyperedgeBaseMass
      hyperedgeWeight vertexWeight node hyperedge.val i

/-- Normalizador explícito da construção. -/
noncomputable def lagrangeKernelNormalizer {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ) : ℝ :=
  1 + lagrangeTotalBaseMass
    hyperedges hyperedgeWeight vertexWeight node

/-- Kernel hipergáfico vetorial com resíduos privados por linha. -/
noncomputable def lagrangeHypergraphKernel {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ) :
    ι → VectorHyperOutput hyperedges → ℝ :=
  fun i output => match output with
  | Sum.inl hyperedge =>
      lagrangeHyperedgeBaseMass hyperedgeWeight vertexWeight node
        hyperedge.val i /
        lagrangeKernelNormalizer hyperedges hyperedgeWeight vertexWeight node
  | Sum.inr privateVertex =>
      if i = privateVertex then
        1 - lagrangeIncidentBaseMass hyperedges hyperedgeWeight
          vertexWeight node i /
          lagrangeKernelNormalizer hyperedges hyperedgeWeight vertexWeight node
      else 0

/-- Cada massa bruta é não negativa sob pesos de hiperaresta não negativos e
pesos de vértice positivos. -/
theorem lagrangeHyperedgeBaseMass_nonneg {ι : Type*} [DecidableEq ι]
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ)
    (hhyperedgeWeight : ∀ hyperedge, 0 ≤ hyperedgeWeight hyperedge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i)
    (hyperedge : Finset ι) (i : ι) :
    0 ≤ lagrangeHyperedgeBaseMass
      hyperedgeWeight vertexWeight node hyperedge i := by
  unfold lagrangeHyperedgeBaseMass
  split_ifs
  · exact div_nonneg
      (mul_nonneg (hhyperedgeWeight hyperedge) (abs_nonneg _))
      (hvertexWeight i).le
  · exact le_rfl

/-- A massa bruta incidente é dominada pela massa bruta total. -/
theorem lagrangeIncidentBaseMass_le_total {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ)
    (hhyperedgeWeight : ∀ hyperedge, 0 ≤ hyperedgeWeight hyperedge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i) (i : ι) :
    lagrangeIncidentBaseMass hyperedges hyperedgeWeight vertexWeight node i ≤
      lagrangeTotalBaseMass hyperedges hyperedgeWeight vertexWeight node := by
  classical
  unfold lagrangeIncidentBaseMass lagrangeTotalBaseMass
  apply Finset.sum_le_sum
  intro hyperedge hhyperedge
  exact Finset.single_le_sum
    (fun j hj => lagrangeHyperedgeBaseMass_nonneg
      hyperedgeWeight vertexWeight node hhyperedgeWeight hvertexWeight
      hyperedge.val j)
    (Finset.mem_univ i)

/-- O normalizador explícito é estritamente positivo. -/
theorem lagrangeKernelNormalizer_pos {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ)
    (hhyperedgeWeight : ∀ hyperedge, 0 ≤ hyperedgeWeight hyperedge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i) :
    0 < lagrangeKernelNormalizer
      hyperedges hyperedgeWeight vertexWeight node := by
  have htotal : 0 ≤ lagrangeTotalBaseMass
      hyperedges hyperedgeWeight vertexWeight node := by
    unfold lagrangeTotalBaseMass
    apply Finset.sum_nonneg
    intro hyperedge hhyperedge
    apply Finset.sum_nonneg
    intro i hi
    exact lagrangeHyperedgeBaseMass_nonneg
      hyperedgeWeight vertexWeight node hhyperedgeWeight hvertexWeight
      hyperedge.val i
  unfold lagrangeKernelNormalizer
  linarith

/-- Depois da normalização, toda massa incidente é no máximo um. -/
theorem lagrangeIncidentMass_div_normalizer_le_one {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ)
    (hhyperedgeWeight : ∀ hyperedge, 0 ≤ hyperedgeWeight hyperedge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i) (i : ι) :
    lagrangeIncidentBaseMass hyperedges hyperedgeWeight vertexWeight node i /
        lagrangeKernelNormalizer hyperedges hyperedgeWeight vertexWeight node ≤
      1 := by
  apply (div_le_one
    (lagrangeKernelNormalizer_pos hyperedges hyperedgeWeight
      vertexWeight node hhyperedgeWeight hvertexWeight)).2
  calc
    lagrangeIncidentBaseMass hyperedges hyperedgeWeight vertexWeight node i ≤
        lagrangeTotalBaseMass hyperedges hyperedgeWeight vertexWeight node :=
      lagrangeIncidentBaseMass_le_total hyperedges hyperedgeWeight
        vertexWeight node hhyperedgeWeight hvertexWeight i
    _ ≤ lagrangeKernelNormalizer
        hyperedges hyperedgeWeight vertexWeight node := by
      unfold lagrangeKernelNormalizer
      linarith

/-- A construção normalizada e completada por saídas privadas é um kernel
estocástico finito. -/
theorem lagrangeHypergraphKernel_isKernel {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ)
    (hhyperedgeWeight : ∀ hyperedge, 0 ≤ hyperedgeWeight hyperedge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i) :
    POM.IsKernel
      (lagrangeHypergraphKernel hyperedges hyperedgeWeight vertexWeight node) := by
  classical
  have hnormalizer := lagrangeKernelNormalizer_pos
    hyperedges hyperedgeWeight vertexWeight node
    hhyperedgeWeight hvertexWeight
  constructor
  · intro i output
    cases output with
    | inl hyperedge =>
        exact div_nonneg
          (lagrangeHyperedgeBaseMass_nonneg
            hyperedgeWeight vertexWeight node hhyperedgeWeight hvertexWeight
            hyperedge.val i)
          hnormalizer.le
    | inr privateVertex =>
        simp only [lagrangeHypergraphKernel]
        split_ifs
        · exact sub_nonneg.mpr
            (lagrangeIncidentMass_div_normalizer_le_one
              hyperedges hyperedgeWeight vertexWeight node
              hhyperedgeWeight hvertexWeight i)
        · exact le_rfl
  · intro i
    rw [Fintype.sum_sum_type]
    change
      (∑ hyperedge : hyperedges,
          lagrangeHyperedgeBaseMass hyperedgeWeight vertexWeight node
            hyperedge.val i /
            lagrangeKernelNormalizer hyperedges hyperedgeWeight
              vertexWeight node) +
        (∑ privateVertex,
          if i = privateVertex then
            1 - lagrangeIncidentBaseMass hyperedges hyperedgeWeight
              vertexWeight node i /
              lagrangeKernelNormalizer hyperedges hyperedgeWeight
                vertexWeight node
          else 0) = 1
    rw [← Finset.sum_div]
    change
      lagrangeIncidentBaseMass hyperedges hyperedgeWeight vertexWeight node i /
          lagrangeKernelNormalizer hyperedges hyperedgeWeight vertexWeight node +
        (∑ privateVertex,
          if i = privateVertex then
            1 - lagrangeIncidentBaseMass hyperedges hyperedgeWeight
              vertexWeight node i /
              lagrangeKernelNormalizer hyperedges hyperedgeWeight
                vertexWeight node
          else 0) = 1
    simp [eq_comm]

end PerfisMinimax
