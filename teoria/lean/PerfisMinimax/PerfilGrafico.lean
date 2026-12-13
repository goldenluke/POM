import PerfisMinimax.KernelGrafico

namespace PerfisMinimax

/-!
Elevação da ponte grafo--kernel ao perfil por cardinalidade. A densidade é
maximizada sobre conjuntos não vazios com no máximo `k` vértices, e o mesmo
valor é obtido ao restringir o suporte dos priors a no máximo `k` pontos.
-/

/-- Subconjuntos não vazios de cardinalidade no máximo `k`. -/
noncomputable def nonemptyVertexSetsUpTo (ι : Type*) [Fintype ι]
    (k : ℕ) : Finset (Finset ι) := by
  classical
  exact Finset.univ.powerset.filter
    (fun vertices => vertices.Nonempty ∧ vertices.card ≤ k)

/-- Densidade induzida máxima entre conjuntos de tamanho no máximo `k`. -/
noncomputable def maximumWeightedDensityUpTo {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (edges : Finset (ι × ι)) (edgeWeight : ι × ι → ℝ)
    (vertexWeight : ι → ℝ) (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  (nonemptyVertexSetsUpTo ι k).sup'
    (by
      classical
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨{i}, by simp [nonemptyVertexSetsUpTo, hk]⟩)
    (weightedInducedDensity edges edgeWeight vertexWeight)

/-- Todo conjunto admissível é limitado pela densidade máxima truncada. -/
theorem weightedInducedDensity_le_maximumUpTo {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (edges : Finset (ι × ι)) (edgeWeight : ι × ι → ℝ)
    (vertexWeight : ι → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (vertices : Finset ι) (hvertices : vertices.Nonempty)
    (hcard : vertices.card ≤ k) :
    weightedInducedDensity edges edgeWeight vertexWeight vertices ≤
      maximumWeightedDensityUpTo edges edgeWeight vertexWeight k hk := by
  classical
  unfold maximumWeightedDensityUpTo
  apply Finset.le_sup'
  simp [nonemptyVertexSetsUpTo, hvertices, hcard]

/-- Forma multiplicativa da cota de densidade truncada. -/
theorem inducedEdgeWeight_le_maximumUpTo_mul_mass {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (edges : Finset (ι × ι)) (edgeWeight : ι × ι → ℝ)
    (vertexWeight : ι → ℝ) (hvertex : ∀ i, 0 < vertexWeight i)
    (k : ℕ) (hk : 1 ≤ k) (vertices : Finset ι)
    (hcard : vertices.card ≤ k) :
    inducedEdgeWeight edges edgeWeight vertices ≤
      maximumWeightedDensityUpTo edges edgeWeight vertexWeight k hk *
        weightedVertexMass vertexWeight vertices := by
  classical
  by_cases hvertices : vertices.Nonempty
  · have hmass := weightedVertexMass_pos
      vertexWeight vertices hvertex hvertices
    exact (div_le_iff₀ hmass).1
      (weightedInducedDensity_le_maximumUpTo
        edges edgeWeight vertexWeight k hk vertices hvertices hcard)
  · have hempty : vertices = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hvertices
    subst vertices
    simp [inducedEdgeWeight, weightedVertexMass]

/-- A família truncada possui um conjunto que atinge sua densidade máxima. -/
theorem exists_maximumWeightedDensityUpTo_set {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (edges : Finset (ι × ι)) (edgeWeight : ι × ι → ℝ)
    (vertexWeight : ι → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ vertices : Finset ι,
      vertices.Nonempty ∧ vertices.card ≤ k ∧
      weightedInducedDensity edges edgeWeight vertexWeight vertices =
        maximumWeightedDensityUpTo edges edgeWeight vertexWeight k hk := by
  classical
  let family := nonemptyVertexSetsUpTo ι k
  have hfamily : family.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨{i}, by simp [family, nonemptyVertexSetsUpTo, hk]⟩
  obtain ⟨vertices, hvertices, hmaximum⟩ :=
    Finset.exists_mem_eq_sup' hfamily
      (weightedInducedDensity edges edgeWeight vertexWeight)
  have hadmissible : vertices.Nonempty ∧ vertices.card ≤ k := by
    simpa [family, nonemptyVertexSetsUpTo] using hvertices
  exact ⟨vertices, hadmissible.1, hadmissible.2, hmaximum.symm⟩

/-- Igualdade exata entre densidade truncada e máximo do funcional pareado
sobre priors com suporte de cardinalidade no máximo `k`. -/
theorem maximumWeightedDensityUpTo_sparseDual_exact {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (edgeWeight : ι × ι → ℝ)
    (k : ℕ) (hk : 1 ≤ k) :
    (∀ prior : ι → ℝ, POM.IsPrior prior →
      (POM.priorSupport prior).card ≤ k →
      graphPairFunctional edges edgeWeight prior ≤
        maximumWeightedDensityUpTo
          edges edgeWeight (fun _ => 1) k hk) ∧
    ∃ prior : ι → ℝ,
      POM.IsPrior prior ∧
      (POM.priorSupport prior).card ≤ k ∧
      graphPairFunctional edges edgeWeight prior =
        maximumWeightedDensityUpTo
          edges edgeWeight (fun _ => 1) k hk := by
  classical
  let density := maximumWeightedDensityUpTo
    edges edgeWeight (fun _ : ι => 1) k hk
  have hupper : ∀ prior : ι → ℝ, POM.IsPrior prior →
      (POM.priorSupport prior).card ≤ k →
      graphPairFunctional edges edgeWeight prior ≤ density := by
    intro prior hprior hcard
    have hsupport : positiveSupport prior ⊆ POM.priorSupport prior := by
      intro i hi
      have hpositive : 0 < prior i := by
        simpa [positiveSupport] using hi
      simp [POM.priorSupport, ne_of_gt hpositive]
    have hbound : ∀ vertices : Finset ι,
        vertices ⊆ POM.priorSupport prior →
        inducedEdgeWeight edges edgeWeight vertices ≤
          density * ∑ i ∈ vertices, (1 : ℝ) := by
      intro vertices hvertices
      have hverticesCard : vertices.card ≤ k :=
        (Finset.card_le_card hvertices).trans hcard
      simpa [density, weightedVertexMass] using
        (inducedEdgeWeight_le_maximumUpTo_mul_mass
          edges edgeWeight (fun _ : ι => 1) (by simp)
          k hk vertices hverticesCard)
    have hcoarea := graphPairFunctional_le_density_on_support
      edges edgeWeight (fun _ : ι => 1) prior density
      (POM.priorSupport prior) hprior.1 hsupport hbound
    have hvertex : graphVertexFunctional (fun _ : ι => 1) prior = 1 := by
      simpa [graphVertexFunctional] using hprior.2
    simpa [hvertex] using hcoarea
  obtain ⟨vertices, hvertices, hverticesCard, hmaximum⟩ :=
    exists_maximumWeightedDensityUpTo_set
      edges edgeWeight (fun _ : ι => 1) k hk
  let prior := weightedUniformPrior (fun _ : ι => 1) vertices
  have hprior : POM.IsPrior prior :=
    weightedUniformPrior_isPrior (fun _ : ι => 1) vertices
      (by simp) hvertices
  have hsupportSubset : POM.priorSupport prior ⊆ vertices := by
    intro i hi
    have hne : prior i ≠ 0 := by
      simpa [POM.priorSupport] using hi
    by_contra hinot
    have hzero : prior i = 0 := by
      simp [prior, weightedUniformPrior, hinot]
    exact hne hzero
  have hsupportCard : (POM.priorSupport prior).card ≤ k :=
    (Finset.card_le_card hsupportSubset).trans hverticesCard
  have hvalue : graphPairFunctional edges edgeWeight prior = density := by
    have hattain := graphPairFunctional_weightedUniformPrior
      edges edgeWeight (fun _ : ι => 1) vertices
      (by simp) hvertices
    have hheight :
        priorHeight (fun _ : ι => 1) prior = prior := by
      funext i
      simp [priorHeight]
    rw [hheight, hmaximum] at hattain
    exact hattain
  exact ⟨hupper, prior, hprior, hsupportCard, hvalue⟩

/-- Forma de perfil da ponte grafo--kernel. Todo prior `k`-esparso tem um
mínimo de Bayes limitado pela densidade truncada, e algum prior `k`-esparso
atinge exatamente essa densidade. -/
theorem graphKernel_sparseBayes_eq_densityUpTo {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (target : ι → ℝ) (coefficient : ℝ)
    (k : ℕ) (hk : 1 ≤ k)
    (hcoefficient : 0 ≤ coefficient)
    (hloopless : ∀ edge ∈ edges, edge.1 ≠ edge.2)
    (htarget : ∀ edge ∈ edges, target edge.1 ≠ target edge.2)
    (hcapacity : ∀ i,
      graphIncidentMass edges target coefficient i ≤ 1) :
    (∀ prior : ι → ℝ, POM.IsPrior prior →
      (POM.priorSupport prior).card ≤ k →
      POM.IsMinimumValue
        (fun action => POM.bayesLoss
          (graphKernel edges target coefficient)
          target (fun _ => 1) prior action)
        (graphPairFunctional edges (fun _ => coefficient) prior) ∧
      graphPairFunctional edges (fun _ => coefficient) prior ≤
        maximumWeightedDensityUpTo
          edges (fun _ => coefficient) (fun _ => 1) k hk) ∧
    ∃ prior : ι → ℝ,
      POM.IsPrior prior ∧
      (POM.priorSupport prior).card ≤ k ∧
      POM.IsMinimumValue
        (fun action => POM.bayesLoss
          (graphKernel edges target coefficient)
          target (fun _ => 1) prior action)
        (maximumWeightedDensityUpTo
          edges (fun _ => coefficient) (fun _ => 1) k hk) := by
  rcases maximumWeightedDensityUpTo_sparseDual_exact
      edges (fun _ => coefficient) k hk with
    ⟨hupper, maximizingPrior, hmaximizingPrior,
      hmaximizingSupport, hmaximizingValue⟩
  constructor
  · intro prior hprior hsupport
    exact ⟨graphKernel_bayes_minimum
      edges target prior coefficient hprior hcoefficient
      hloopless htarget hcapacity,
      hupper prior hprior hsupport⟩
  · refine ⟨maximizingPrior, hmaximizingPrior,
      hmaximizingSupport, ?_⟩
    rw [← hmaximizingValue]
    exact graphKernel_bayes_minimum
      edges target maximizingPrior coefficient hmaximizingPrior
      hcoefficient hloopless htarget hcapacity

end PerfisMinimax
