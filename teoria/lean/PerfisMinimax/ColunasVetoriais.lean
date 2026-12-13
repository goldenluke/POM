import PerfisMinimax.KernelVetorial

namespace PerfisMinimax

open Polynomial

/-!
Identidade entre as colunas compartilhadas do kernel vetorial e os problemas
locais de interpolação associados às hiperarestas.
-/

/-- Perda de Bayes de uma coluna vetorial para uma decisão polinomial. A
escala é o normalizador usado na construção do kernel. -/
noncomputable def lagrangeVectorColumnLoss {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node prior : ι → ℝ)
    (r : ℕ) (output : VectorHyperOutput hyperedges)
    (polynomial : ℝ[X]) : ℝ :=
  ∑ i, prior i *
    lagrangeHypergraphKernel hyperedges hyperedgeWeight vertexWeight node
      i output *
    lagrangeKernelNormalizer hyperedges hyperedgeWeight vertexWeight node *
    |lagrangeResidual r node polynomial i|

/-- Uma coluna compartilhada coincide exatamente com o peso da hiperaresta
vezes o objetivo local cujos pesos são as alturas `prior i / vertexWeight i`. -/
theorem lagrangeVector_sharedColumn_identity {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node prior : ι → ℝ)
    (r : ℕ) (hyperedge : hyperedges) (polynomial : ℝ[X])
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i) :
    lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
        node prior r (Sum.inl hyperedge) polynomial =
      hyperedgeWeight hyperedge.val *
        lagrangeLocalObjective hyperedge.val r node
          (fun i => prior i / vertexWeight i) polynomial := by
  classical
  have hnormalizer : lagrangeKernelNormalizer hyperedges hyperedgeWeight
      vertexWeight node ≠ 0 := ne_of_gt
    (lagrangeKernelNormalizer_pos hyperedges hyperedgeWeight
      vertexWeight node hhyperedgeWeight hvertexWeight)
  unfold lagrangeVectorColumnLoss lagrangeHypergraphKernel
  change
    (∑ i,
      prior i *
        (lagrangeHyperedgeBaseMass hyperedgeWeight vertexWeight node
          hyperedge.val i /
          lagrangeKernelNormalizer hyperedges hyperedgeWeight
            vertexWeight node) *
        lagrangeKernelNormalizer hyperedges hyperedgeWeight
          vertexWeight node *
        |lagrangeResidual r node polynomial i|) = _
  let sharedTerm : ι → ℝ := fun i =>
    prior i * lagrangeHyperedgeBaseMass hyperedgeWeight vertexWeight node
      hyperedge.val i * |lagrangeResidual r node polynomial i|
  have hcancel :
      (∑ i,
        prior i *
          (lagrangeHyperedgeBaseMass hyperedgeWeight vertexWeight node
            hyperedge.val i /
            lagrangeKernelNormalizer hyperedges hyperedgeWeight
              vertexWeight node) *
          lagrangeKernelNormalizer hyperedges hyperedgeWeight
            vertexWeight node *
          |lagrangeResidual r node polynomial i|) =
        ∑ i, sharedTerm i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [sharedTerm]
    field_simp [hnormalizer]
  rw [hcancel]
  have hrestrict :
      (∑ i, sharedTerm i) =
        ∑ i ∈ hyperedge.val, sharedTerm i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ hyperedge.val)
    intro i hi hinot
    simp [sharedTerm, lagrangeHyperedgeBaseMass, hinot]
  rw [hrestrict]
  unfold lagrangeLocalObjective
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [sharedTerm]
  rw [lagrangeHyperedgeBaseMass, if_pos hi, abs_mul]
  field_simp [ne_of_gt (hvertexWeight i)]
  ring

/-- Cota inferior exata de uma coluna compartilhada. -/
theorem lagrangeVector_sharedColumn_lower {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node prior : ι → ℝ)
    (r : ℕ) (hyperedge : hyperedges) (polynomial : ℝ[X])
    (hcard : hyperedge.val.card = r + 1)
    (hinjective : Set.InjOn node hyperedge.val)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i)
    (hprior : ∀ i, 0 ≤ prior i)
    (hdegree : polynomial.degree < (r : WithBot ℕ)) :
    let hnonempty : hyperedge.val.Nonempty := by
      apply Finset.card_pos.mp
      omega
    hyperedgeWeight hyperedge.val *
        hyperedge.val.inf' hnonempty (fun i => prior i / vertexWeight i) ≤
      lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
        node prior r (Sum.inl hyperedge) polynomial := by
  let hnonempty : hyperedge.val.Nonempty := by
    apply Finset.card_pos.mp
    omega
  rw [lagrangeVector_sharedColumn_identity hyperedges hyperedgeWeight
    vertexWeight node prior r hyperedge polynomial
    hhyperedgeWeight hvertexWeight]
  apply mul_le_mul_of_nonneg_left _ (hhyperedgeWeight hyperedge.val)
  apply lagrangeLocalObjective_lower
    hyperedge.val r node (fun i => prior i / vertexWeight i)
    hcard hinjective
  · intro i hi
    exact div_nonneg (hprior i) (hvertexWeight i).le
  · exact hdegree

/-- Uma coluna compartilhada possui um polinômio admissível que atinge a cota
inferior anterior. -/
theorem lagrangeVector_sharedColumn_attained {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node prior : ι → ℝ)
    (r : ℕ) (hyperedge : hyperedges)
    (hcard : hyperedge.val.card = r + 1)
    (hinjective : Set.InjOn node hyperedge.val)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i) :
    let hnonempty : hyperedge.val.Nonempty := by
      apply Finset.card_pos.mp
      omega
    ∃ polynomial : ℝ[X],
      polynomial.degree < (r : WithBot ℕ) ∧
      lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
          node prior r (Sum.inl hyperedge) polynomial =
        hyperedgeWeight hyperedge.val *
          hyperedge.val.inf' hnonempty
            (fun i => prior i / vertexWeight i) := by
  let hnonempty : hyperedge.val.Nonempty := by
    apply Finset.card_pos.mp
    omega
  obtain ⟨polynomial, hdegree, hvalue⟩ :=
    lagrangeLocalObjective_attained hyperedge.val r node
      (fun i => prior i / vertexWeight i) hcard hinjective
  refine ⟨polynomial, hdegree, ?_⟩
  rw [lagrangeVector_sharedColumn_identity hyperedges hyperedgeWeight
    vertexWeight node prior r hyperedge polynomial
    hhyperedgeWeight hvertexWeight, hvalue]

/-- Valor exato de toda coluna compartilhada da construção. -/
theorem lagrangeVector_sharedColumn_minimum_exact {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node prior : ι → ℝ)
    (r : ℕ) (hyperedge : hyperedges)
    (hcard : hyperedge.val.card = r + 1)
    (hinjective : Set.InjOn node hyperedge.val)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i)
    (hprior : ∀ i, 0 ≤ prior i) :
    let hnonempty : hyperedge.val.Nonempty := by
      apply Finset.card_pos.mp
      omega
    (∀ polynomial : ℝ[X], polynomial.degree < (r : WithBot ℕ) →
      hyperedgeWeight hyperedge.val *
          hyperedge.val.inf' hnonempty
            (fun i => prior i / vertexWeight i) ≤
        lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
          node prior r (Sum.inl hyperedge) polynomial) ∧
    ∃ polynomial : ℝ[X],
      polynomial.degree < (r : WithBot ℕ) ∧
      lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
          node prior r (Sum.inl hyperedge) polynomial =
        hyperedgeWeight hyperedge.val *
          hyperedge.val.inf' hnonempty
            (fun i => prior i / vertexWeight i) := by
  dsimp only
  constructor
  · intro polynomial hdegree
    exact lagrangeVector_sharedColumn_lower hyperedges hyperedgeWeight
      vertexWeight node prior r hyperedge polynomial hcard hinjective
      hhyperedgeWeight hvertexWeight hprior hdegree
  · exact lagrangeVector_sharedColumn_attained hyperedges hyperedgeWeight
      vertexWeight node prior r hyperedge hcard hinjective
      hhyperedgeWeight hvertexWeight

/-- Toda perda colunar é não negativa sob um prior não negativo. -/
theorem lagrangeVectorColumnLoss_nonneg {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node prior : ι → ℝ)
    (r : ℕ) (output : VectorHyperOutput hyperedges)
    (polynomial : ℝ[X])
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i)
    (hprior : ∀ i, 0 ≤ prior i) :
    0 ≤ lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
      node prior r output polynomial := by
  unfold lagrangeVectorColumnLoss
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (hprior i)
        ((lagrangeHypergraphKernel_isKernel hyperedges hyperedgeWeight
          vertexWeight node hhyperedgeWeight hvertexWeight).1 i output))
      (lagrangeKernelNormalizer_pos hyperedges hyperedgeWeight
        vertexWeight node hhyperedgeWeight hvertexWeight).le)
    (abs_nonneg _)

/-- A coluna privada de um histórico admite perda zero com um polinômio
constante, desde que `r ≥ 1`. -/
theorem lagrangeVector_privateColumn_attained_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node prior : ι → ℝ)
    (r : ℕ) (hr : 1 ≤ r) (privateVertex : ι) :
    let polynomial : ℝ[X] := Polynomial.C (node privateVertex ^ r)
    polynomial.degree < (r : WithBot ℕ) ∧
      lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
        node prior r (Sum.inr privateVertex) polynomial = 0 := by
  let polynomial : ℝ[X] := Polynomial.C (node privateVertex ^ r)
  constructor
  · calc
      polynomial.degree ≤ (0 : WithBot ℕ) := by
        exact Polynomial.degree_C_le
      _ < (r : WithBot ℕ) := by
        exact WithBot.coe_lt_coe.mpr (Nat.zero_lt_of_lt hr)
  · unfold lagrangeVectorColumnLoss lagrangeHypergraphKernel
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hiv : i = privateVertex
    · subst i
      simp [polynomial, lagrangeResidual]
    · simp [hiv]

/-- O mínimo de toda coluna privada é exatamente zero. -/
theorem lagrangeVector_privateColumn_minimum_exact {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node prior : ι → ℝ)
    (r : ℕ) (hr : 1 ≤ r) (privateVertex : ι)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i)
    (hprior : ∀ i, 0 ≤ prior i) :
    (∀ polynomial : ℝ[X], polynomial.degree < (r : WithBot ℕ) →
      0 ≤ lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
        node prior r (Sum.inr privateVertex) polynomial) ∧
    ∃ polynomial : ℝ[X],
      polynomial.degree < (r : WithBot ℕ) ∧
      lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
        node prior r (Sum.inr privateVertex) polynomial = 0 := by
  constructor
  · intro polynomial hdegree
    exact lagrangeVectorColumnLoss_nonneg hyperedges hyperedgeWeight
      vertexWeight node prior r (Sum.inr privateVertex) polynomial
      hhyperedgeWeight hvertexWeight hprior
  · let polynomial : ℝ[X] := Polynomial.C (node privateVertex ^ r)
    have hattained := lagrangeVector_privateColumn_attained_zero
      hyperedges hyperedgeWeight vertexWeight node prior r hr privateVertex
    dsimp only at hattained
    exact ⟨polynomial, hattained⟩

end PerfisMinimax
