import PerfisMinimax.ColunasVetoriais

namespace PerfisMinimax

open Polynomial

/-!
Agregação das colunas vetoriais: o mínimo da perda de Bayes para um prior
fixado coincide exatamente com o funcional hipergáfico ponderado.
-/

/-- Uma ação vetorial atribui um polinômio admissível a cada saída. -/
def IsAdmissiblePolynomialAction {ν : Type*}
    (r : ℕ) (action : ν → ℝ[X]) : Prop :=
  ∀ output, (action output).degree < (r : WithBot ℕ)

/-- Perda de Bayes agregada da construção vetorial. -/
noncomputable def lagrangeVectorBayesLoss {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node prior : ι → ℝ)
    (r : ℕ) (action : VectorHyperOutput hyperedges → ℝ[X]) : ℝ :=
  ∑ output, lagrangeVectorColumnLoss hyperedges hyperedgeWeight
    vertexWeight node prior r output (action output)

/-- Todo problema de Bayes admissível é limitado inferiormente pelo funcional
hipergáfico avaliado nas alturas `prior i / vertexWeight i`. -/
theorem lagrangeVectorBayesLoss_lower {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node prior : ι → ℝ)
    (r : ℕ) (hr : 1 ≤ r)
    (huniform : ∀ edge ∈ hyperedges, edge.card = r + 1)
    (hinjective : ∀ edge ∈ hyperedges, Set.InjOn node edge)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i)
    (hprior : ∀ i, 0 ≤ prior i)
    (action : VectorHyperOutput hyperedges → ℝ[X])
    (haction : IsAdmissiblePolynomialAction r action) :
    hypergraphFunctional hyperedges hyperedgeWeight
        (fun i => prior i / vertexWeight i) ≤
      lagrangeVectorBayesLoss hyperedges hyperedgeWeight vertexWeight
        node prior r action := by
  classical
  unfold lagrangeVectorBayesLoss
  rw [Fintype.sum_sum_type]
  have hshared :
      hypergraphFunctional hyperedges hyperedgeWeight
          (fun i => prior i / vertexWeight i) ≤
        ∑ edge : hyperedges,
          lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
            node prior r (Sum.inl edge) (action (Sum.inl edge)) := by
    have hfunctional :
        hypergraphFunctional hyperedges hyperedgeWeight
            (fun i => prior i / vertexWeight i) =
          ∑ edge : hyperedges,
            hyperedgeWeight edge.val *
              hyperedgeMinimum (fun i => prior i / vertexWeight i)
                edge.val := by
      unfold hypergraphFunctional
      simpa only [Finset.attach_eq_univ] using
        (Finset.sum_attach hyperedges
          (fun edge => hyperedgeWeight edge *
            hyperedgeMinimum (fun i => prior i / vertexWeight i) edge)).symm
    rw [hfunctional]
    apply Finset.sum_le_sum
    intro edge hedge
    have hcard := huniform edge.val edge.property
    have hnonempty : edge.val.Nonempty := by
      apply Finset.card_pos.mp
      omega
    unfold hyperedgeMinimum
    simp only [hnonempty, dite_true]
    exact lagrangeVector_sharedColumn_lower hyperedges hyperedgeWeight
      vertexWeight node prior r edge (action (Sum.inl edge))
      hcard (hinjective edge.val edge.property) hhyperedgeWeight
      hvertexWeight hprior (haction (Sum.inl edge))
  have hprivate :
      0 ≤ ∑ privateVertex,
        lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
          node prior r (Sum.inr privateVertex) (action (Sum.inr privateVertex)) := by
    apply Finset.sum_nonneg
    intro privateVertex hprivateVertex
    exact lagrangeVectorColumnLoss_nonneg hyperedges hyperedgeWeight
      vertexWeight node prior r (Sum.inr privateVertex)
      (action (Sum.inr privateVertex)) hhyperedgeWeight hvertexWeight hprior
  linarith

/-- Para todo prior não negativo existe uma ação admissível que atinge o
funcional hipergáfico. -/
theorem lagrangeVectorBayesLoss_attained {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node prior : ι → ℝ)
    (r : ℕ) (hr : 1 ≤ r)
    (huniform : ∀ edge ∈ hyperedges, edge.card = r + 1)
    (hinjective : ∀ edge ∈ hyperedges, Set.InjOn node edge)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i) :
    ∃ action : VectorHyperOutput hyperedges → ℝ[X],
      IsAdmissiblePolynomialAction r action ∧
      lagrangeVectorBayesLoss hyperedges hyperedgeWeight vertexWeight
          node prior r action =
        hypergraphFunctional hyperedges hyperedgeWeight
          (fun i => prior i / vertexWeight i) := by
  classical
  have hsharedExists : ∀ edge : hyperedges,
      ∃ polynomial : ℝ[X],
        polynomial.degree < (r : WithBot ℕ) ∧
        lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
            node prior r (Sum.inl edge) polynomial =
          hyperedgeWeight edge.val *
            edge.val.inf' (by
              apply Finset.card_pos.mp
              rw [huniform edge.val edge.property]
              omega) (fun i => prior i / vertexWeight i) := by
    intro edge
    exact lagrangeVector_sharedColumn_attained hyperedges hyperedgeWeight
      vertexWeight node prior r edge (huniform edge.val edge.property)
      (hinjective edge.val edge.property) hhyperedgeWeight hvertexWeight
  choose sharedAction hsharedDegree hsharedValue using hsharedExists
  let action : VectorHyperOutput hyperedges → ℝ[X] := fun output =>
    match output with
    | Sum.inl edge => sharedAction edge
    | Sum.inr privateVertex => Polynomial.C (node privateVertex ^ r)
  refine ⟨action, ?_, ?_⟩
  · intro output
    cases output with
    | inl edge => exact hsharedDegree edge
    | inr privateVertex =>
        exact (lagrangeVector_privateColumn_attained_zero
          hyperedges hyperedgeWeight vertexWeight node prior r hr
          privateVertex).1
  · unfold lagrangeVectorBayesLoss
    rw [Fintype.sum_sum_type]
    have hsharedSum :
        (∑ edge : hyperedges,
          lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
            node prior r (Sum.inl edge) (action (Sum.inl edge))) =
        hypergraphFunctional hyperedges hyperedgeWeight
          (fun i => prior i / vertexWeight i) := by
      have hfunctional :
          hypergraphFunctional hyperedges hyperedgeWeight
              (fun i => prior i / vertexWeight i) =
            ∑ edge : hyperedges,
              hyperedgeWeight edge.val *
                hyperedgeMinimum (fun i => prior i / vertexWeight i)
                  edge.val := by
        unfold hypergraphFunctional
        simpa only [Finset.attach_eq_univ] using
          (Finset.sum_attach hyperedges
            (fun edge => hyperedgeWeight edge *
              hyperedgeMinimum (fun i => prior i / vertexWeight i) edge)).symm
      rw [hfunctional]
      apply Finset.sum_congr rfl
      intro edge hedge
      have hnonempty : edge.val.Nonempty := by
        apply Finset.card_pos.mp
        rw [huniform edge.val edge.property]
        omega
      unfold hyperedgeMinimum
      simp only [hnonempty, dite_true]
      simpa [action] using hsharedValue edge
    rw [hsharedSum]
    have hprivateZero :
        (∑ privateVertex,
          lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
            node prior r (Sum.inr privateVertex)
              (action (Sum.inr privateVertex))) = 0 := by
      apply Finset.sum_eq_zero
      intro privateVertex hprivateVertex
      simpa [action] using
        (lagrangeVector_privateColumn_attained_zero
          hyperedges hyperedgeWeight vertexWeight node prior r hr
          privateVertex).2
    rw [hprivateZero, add_zero]

/-- Identidade exata do problema de Bayes vetorial para prior fixado. -/
theorem lagrangeVectorBayesLoss_minimum_exact {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node prior : ι → ℝ)
    (r : ℕ) (hr : 1 ≤ r)
    (huniform : ∀ edge ∈ hyperedges, edge.card = r + 1)
    (hinjective : ∀ edge ∈ hyperedges, Set.InjOn node edge)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i)
    (hprior : ∀ i, 0 ≤ prior i) :
    (∀ action : VectorHyperOutput hyperedges → ℝ[X],
      IsAdmissiblePolynomialAction r action →
      hypergraphFunctional hyperedges hyperedgeWeight
          (fun i => prior i / vertexWeight i) ≤
        lagrangeVectorBayesLoss hyperedges hyperedgeWeight vertexWeight
          node prior r action) ∧
    ∃ action : VectorHyperOutput hyperedges → ℝ[X],
      IsAdmissiblePolynomialAction r action ∧
      lagrangeVectorBayesLoss hyperedges hyperedgeWeight vertexWeight
          node prior r action =
        hypergraphFunctional hyperedges hyperedgeWeight
          (fun i => prior i / vertexWeight i) := by
  constructor
  · intro action haction
    exact lagrangeVectorBayesLoss_lower hyperedges hyperedgeWeight
      vertexWeight node prior r hr huniform hinjective hhyperedgeWeight
      hvertexWeight hprior action haction
  · exact lagrangeVectorBayesLoss_attained hyperedges hyperedgeWeight
      vertexWeight node prior r hr huniform hinjective hhyperedgeWeight
      hvertexWeight

end PerfisMinimax
