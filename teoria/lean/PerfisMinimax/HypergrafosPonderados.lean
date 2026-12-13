import PerfisMinimax.PerfilGrafico

namespace PerfisMinimax

/-!
Funcional hipergrafico ponderado e argumento de camadas finito. Esta camada
formaliza a identidade de densidade do Teorema hipergrafico sem ainda
internalizar a construção vetorial por interpolação.
-/

/-- Mínimo das alturas numa hiperaresta; hiperarestas vazias contribuem zero. -/
noncomputable def hyperedgeMinimum {ι : Type*}
    (height : ι → ℝ) (hyperedge : Finset ι) : ℝ := by
  classical
  exact if h : hyperedge.Nonempty then hyperedge.inf' h height else 0

/-- Funcional hipergrafico avaliado em alturas de vértices. -/
noncomputable def hypergraphFunctional {ι : Type*}
    (hyperedges : Finset (Finset ι)) (weight : Finset ι → ℝ)
    (height : ι → ℝ) : ℝ :=
  ∑ hyperedge ∈ hyperedges,
    weight hyperedge * hyperedgeMinimum height hyperedge

/-- Peso das hiperarestas inteiramente contidas num conjunto de vértices. -/
noncomputable def inducedHyperedgeWeight {ι : Type*}
    (hyperedges : Finset (Finset ι)) (weight : Finset ι → ℝ)
    (vertices : Finset ι) : ℝ := by
  classical
  exact ∑ hyperedge ∈ hyperedges,
    if hyperedge ⊆ vertices then weight hyperedge else 0

/-- Subtrair uma constante de todos os valores desloca o mínimo pela mesma
constante. -/
theorem inf_sub_const {ι : Type*} (vertices : Finset ι)
    (hvertices : vertices.Nonempty) (height : ι → ℝ) (delta : ℝ) :
    vertices.inf' hvertices (fun i => height i - delta) =
      vertices.inf' hvertices height - delta := by
  apply le_antisymm
  · obtain ⟨i, hi, hminimum⟩ :=
      Finset.exists_mem_eq_inf' hvertices height
    calc
      vertices.inf' hvertices (fun j => height j - delta) ≤
          height i - delta := Finset.inf'_le _ hi
      _ = vertices.inf' hvertices height - delta := by rw [hminimum]
  · apply Finset.le_inf' hvertices
    intro i hi
    exact sub_le_sub_right (Finset.inf'_le height hi) delta

/-- Fora do suporte positivo, uma altura não negativa é zero. -/
theorem eq_zero_of_not_mem_positiveSupport {ι : Type*} [Fintype ι]
    (height : ι → ℝ) (hheight : ∀ i, 0 ≤ height i)
    (i : ι) (hi : i ∉ positiveSupport height) :
    height i = 0 := by
  have hnot : ¬ 0 < height i := by
    simpa [positiveSupport] using hi
  exact le_antisymm (le_of_not_gt hnot) (hheight i)

/-- Mínimo de uma hiperaresta inteiramente ativa após remover a primeira
camada. -/
theorem hyperedgeMinimum_peel_of_subset {ι : Type*} [Fintype ι]
    (height : ι → ℝ) (hheight : ∀ i, 0 ≤ height i)
    (hsupport : (positiveSupport height).Nonempty)
    (hyperedge : Finset ι) (hhyperedge : hyperedge.Nonempty)
    (hsubset : hyperedge ⊆ positiveSupport height) :
    hyperedgeMinimum height hyperedge =
      (positiveSupport height).inf' hsupport height +
        hyperedgeMinimum (peelPositiveLayer height) hyperedge := by
  classical
  let delta := (positiveSupport height).inf' hsupport height
  have hpeel : ∀ i ∈ hyperedge,
      peelPositiveLayer height i = height i - delta := by
    intro i hi
    simp [peelPositiveLayer, hsupport, delta, hsubset hi]
  unfold hyperedgeMinimum
  simp only [hhyperedge, dite_true]
  have hcongr := Finset.inf'_congr hhyperedge rfl hpeel
  rw [hcongr, inf_sub_const hyperedge hhyperedge height delta]
  ring

/-- Se uma hiperaresta não vazia contém um vértice fora do suporte positivo,
seu mínimo antes e depois da remoção da camada é zero. -/
theorem hyperedgeMinimum_peel_of_not_subset {ι : Type*} [Fintype ι]
    (height : ι → ℝ) (hheight : ∀ i, 0 ≤ height i)
    (hyperedge : Finset ι) (hhyperedge : hyperedge.Nonempty)
    (hnotSubset : ¬ hyperedge ⊆ positiveSupport height) :
    hyperedgeMinimum height hyperedge = 0 ∧
      hyperedgeMinimum (peelPositiveLayer height) hyperedge = 0 := by
  classical
  obtain ⟨i, hi, hiOutside⟩ := Finset.not_subset.mp hnotSubset
  have hzero := eq_zero_of_not_mem_positiveSupport
    height hheight i hiOutside
  have hpeelNonneg := peelPositiveLayer_nonneg height hheight
  have hpeelZero : peelPositiveLayer height i = 0 := by
    by_cases hsupport : (positiveSupport height).Nonempty
    · simp [peelPositiveLayer, hsupport, hiOutside]
    · simp [peelPositiveLayer, hsupport]
  constructor
  · unfold hyperedgeMinimum
    simp only [hhyperedge, dite_true]
    apply le_antisymm
    · simpa [hzero] using (Finset.inf'_le height hi)
    · exact Finset.le_inf' hhyperedge height (fun j hj => hheight j)
  · unfold hyperedgeMinimum
    simp only [hhyperedge, dite_true]
    apply le_antisymm
    · simpa [hpeelZero] using
        (Finset.inf'_le (peelPositiveLayer height) hi)
    · exact Finset.le_inf' hhyperedge (peelPositiveLayer height)
        (fun j hj => hpeelNonneg j)

/-- Identidade de uma camada para o funcional hipergrafico. -/
theorem hypergraphFunctional_peel {ι : Type*} [Fintype ι]
    (hyperedges : Finset (Finset ι)) (weight : Finset ι → ℝ)
    (height : ι → ℝ) (hheight : ∀ i, 0 ≤ height i)
    (hnonempty : ∀ hyperedge ∈ hyperedges, hyperedge.Nonempty)
    (hsupport : (positiveSupport height).Nonempty) :
    hypergraphFunctional hyperedges weight height =
      (positiveSupport height).inf' hsupport height *
          inducedHyperedgeWeight hyperedges weight (positiveSupport height) +
        hypergraphFunctional hyperedges weight
          (peelPositiveLayer height) := by
  classical
  unfold hypergraphFunctional inducedHyperedgeWeight
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro hyperedge hhyperedge
  have hH := hnonempty hyperedge hhyperedge
  by_cases hsubset : hyperedge ⊆ positiveSupport height
  · have hminimum := hyperedgeMinimum_peel_of_subset
      height hheight hsupport hyperedge hH hsubset
    rw [if_pos hsubset, hminimum]
    ring
  · rcases hyperedgeMinimum_peel_of_not_subset
      height hheight hyperedge hH hsubset with ⟨hzero, hpeelZero⟩
    rw [if_neg hsubset, hzero, hpeelZero]
    ring

/-- Densidade induzida ponderada de um hipergrafo. -/
noncomputable def weightedInducedHypergraphDensity {ι : Type*}
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (vertices : Finset ι) : ℝ :=
  inducedHyperedgeWeight hyperedges hyperedgeWeight vertices /
    weightedVertexMass vertexWeight vertices

/-- Maior densidade induzida ponderada de um hipergrafo finito. -/
noncomputable def maximumWeightedHypergraphDensity {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) : ℝ :=
  (nonemptyVertexSets ι).sup'
    (by
      classical
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨{i}, by simp [nonemptyVertexSets]⟩)
    (weightedInducedHypergraphDensity
      hyperedges hyperedgeWeight vertexWeight)

/-- Subconjuntos não vazios de uma subfamília fixada. -/
noncomputable def nonemptyVertexSubsets {ι : Type*} [Fintype ι]
    (vertices : Finset ι) : Finset (Finset ι) := by
  classical
  exact vertices.powerset.filter Finset.Nonempty

/-- Maior densidade induzida entre os subconjuntos de uma subfamília. Para a
subfamília vazia, o valor é definido como zero. -/
noncomputable def maximumWeightedHypergraphDensityOn {ι : Type*}
    [Fintype ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (vertices : Finset ι) : ℝ := by
  classical
  exact if hfamily : (nonemptyVertexSubsets vertices).Nonempty then
    (nonemptyVertexSubsets vertices).sup' hfamily
      (weightedInducedHypergraphDensity
        hyperedges hyperedgeWeight vertexWeight)
  else 0

/-- Toda densidade de um subconjunto não vazio da subfamília é limitada pela
densidade localizada máxima. -/
theorem weightedInducedHypergraphDensity_le_maximumOn {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (vertices subset : Finset ι)
    (hsubset : subset ⊆ vertices) (hnonempty : subset.Nonempty) :
    weightedInducedHypergraphDensity hyperedges hyperedgeWeight
        vertexWeight subset ≤
      maximumWeightedHypergraphDensityOn hyperedges hyperedgeWeight
        vertexWeight vertices := by
  classical
  have hfamily : (nonemptyVertexSubsets vertices).Nonempty := by
    exact ⟨subset, by
      simp [nonemptyVertexSubsets, hsubset, hnonempty]⟩
  unfold maximumWeightedHypergraphDensityOn
  rw [dif_pos hfamily]
  apply Finset.le_sup'
  simp [nonemptyVertexSubsets, hsubset, hnonempty]

/-- Uma subfamília não vazia possui um subconjunto que atinge sua densidade
localizada máxima. -/
theorem exists_maximumWeightedHypergraphDensityOn_set {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (vertices : Finset ι)
    (hvertices : vertices.Nonempty) :
    ∃ subset : Finset ι,
      subset.Nonempty ∧ subset ⊆ vertices ∧
      weightedInducedHypergraphDensity hyperedges hyperedgeWeight
          vertexWeight subset =
        maximumWeightedHypergraphDensityOn hyperedges hyperedgeWeight
          vertexWeight vertices := by
  classical
  let family := nonemptyVertexSubsets vertices
  have hfamily : family.Nonempty := by
    obtain ⟨i, hi⟩ := hvertices
    exact ⟨{i}, by simp [family, nonemptyVertexSubsets, hi]⟩
  obtain ⟨subset, hsubsetFamily, hmaximum⟩ :=
    Finset.exists_mem_eq_sup' hfamily
      (weightedInducedHypergraphDensity hyperedges hyperedgeWeight
        vertexWeight)
  have hmembership : subset ⊆ vertices ∧ subset.Nonempty := by
    simpa [family, nonemptyVertexSubsets] using hsubsetFamily
  have hsubset : subset ⊆ vertices := hmembership.1
  have hnonempty : subset.Nonempty := hmembership.2
  refine ⟨subset, hnonempty, hsubset, ?_⟩
  unfold maximumWeightedHypergraphDensityOn
  rw [dif_pos hfamily]
  exact hmaximum.symm

/-- Sob pesos não negativos, a densidade localizada máxima é não negativa. -/
theorem maximumWeightedHypergraphDensityOn_nonneg {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (vertices : Finset ι)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i) :
    0 ≤ maximumWeightedHypergraphDensityOn hyperedges hyperedgeWeight
      vertexWeight vertices := by
  classical
  by_cases hvertices : vertices.Nonempty
  · obtain ⟨subset, hsubsetNonempty, hsubset, hvalue⟩ :=
      exists_maximumWeightedHypergraphDensityOn_set hyperedges
        hyperedgeWeight vertexWeight vertices hvertices
    rw [← hvalue]
    unfold weightedInducedHypergraphDensity
    exact div_nonneg
      (by
        unfold inducedHyperedgeWeight
        apply Finset.sum_nonneg
        intro edge hedge
        split_ifs
        · exact hhyperedgeWeight edge
        · exact le_rfl)
      (weightedVertexMass_pos vertexWeight subset hvertexWeight
        hsubsetNonempty).le
  · have hempty : vertices = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hvertices
    subst vertices
    unfold maximumWeightedHypergraphDensityOn
    have hfamily :
        ¬(nonemptyVertexSubsets (∅ : Finset ι)).Nonempty := by
      intro hnonemptyFamily
      obtain ⟨subset, hsubsetFamily⟩ := hnonemptyFamily
      have hmembership : subset ⊆ (∅ : Finset ι) ∧ subset.Nonempty := by
        simpa [nonemptyVertexSubsets] using hsubsetFamily
      have hemptySubset : subset = ∅ := Finset.subset_empty.mp hmembership.1
      subst subset
      exact Finset.not_nonempty_empty hmembership.2
    rw [dif_neg hfamily]

theorem weightedInducedHypergraphDensity_le_maximum {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (vertices : Finset ι)
    (hvertices : vertices.Nonempty) :
    weightedInducedHypergraphDensity
        hyperedges hyperedgeWeight vertexWeight vertices ≤
      maximumWeightedHypergraphDensity
        hyperedges hyperedgeWeight vertexWeight := by
  classical
  unfold maximumWeightedHypergraphDensity
  apply Finset.le_sup'
  simp [nonemptyVertexSets, hvertices]

theorem inducedHyperedgeWeight_le_maximum_mul_mass {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (hvertex : ∀ i, 0 < vertexWeight i)
    (hnonempty : ∀ hyperedge ∈ hyperedges, hyperedge.Nonempty)
    (vertices : Finset ι) :
    inducedHyperedgeWeight hyperedges hyperedgeWeight vertices ≤
      maximumWeightedHypergraphDensity
          hyperedges hyperedgeWeight vertexWeight *
        weightedVertexMass vertexWeight vertices := by
  classical
  by_cases hvertices : vertices.Nonempty
  · have hmass := weightedVertexMass_pos
      vertexWeight vertices hvertex hvertices
    exact (div_le_iff₀ hmass).1
      (weightedInducedHypergraphDensity_le_maximum
        hyperedges hyperedgeWeight vertexWeight vertices hvertices)
  · have hempty : vertices = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hvertices
    subst vertices
    have hzero : inducedHyperedgeWeight hyperedges hyperedgeWeight ∅ = 0 := by
      unfold inducedHyperedgeWeight
      apply Finset.sum_eq_zero
      intro hyperedge hhyperedge
      have hnot : ¬ hyperedge ⊆ (∅ : Finset ι) := by
        intro hsubset
        obtain ⟨i, hi⟩ := hnonempty hyperedge hhyperedge
        simpa using hsubset hi
      simp [hnot]
    simp [hzero, weightedVertexMass]

/-- Forma finita do argumento de camadas para hipergrafos. -/
theorem hypergraphFunctional_le_density {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight height : ι → ℝ) (density : ℝ)
    (hheight : ∀ i, 0 ≤ height i)
    (hnonempty : ∀ hyperedge ∈ hyperedges, hyperedge.Nonempty)
    (hbound : ∀ vertices : Finset ι,
      inducedHyperedgeWeight hyperedges hyperedgeWeight vertices ≤
        density * weightedVertexMass vertexWeight vertices) :
    hypergraphFunctional hyperedges hyperedgeWeight height ≤
      density * graphVertexFunctional vertexWeight height := by
  classical
  generalize hmeasure : (positiveSupport height).card = measure
  induction measure using Nat.strong_induction_on generalizing height with
  | h measure ih =>
      by_cases hsupport : (positiveSupport height).Nonempty
      · let remainder := peelPositiveLayer height
        have hremainderNonneg : ∀ i, 0 ≤ remainder i :=
          peelPositiveLayer_nonneg height hheight
        have hstrict : positiveSupport remainder ⊂ positiveSupport height :=
          peelPositiveLayer_support_ssubset height hheight hsupport
        have hcard : (positiveSupport remainder).card < measure := by
          rw [← hmeasure]
          exact Finset.card_lt_card hstrict
        have hinduction := ih (positiveSupport remainder).card hcard
          remainder hremainderNonneg rfl
        have hdelta : 0 ≤
            (positiveSupport height).inf' hsupport height :=
          (positiveLayer_pos height hsupport).le
        have hlayer := mul_le_mul_of_nonneg_left
          (hbound (positiveSupport height)) hdelta
        rw [hypergraphFunctional_peel hyperedges hyperedgeWeight
          height hheight hnonempty hsupport,
          graphVertexFunctional_peel vertexWeight height hheight hsupport]
        calc
          (positiveSupport height).inf' hsupport height *
                inducedHyperedgeWeight hyperedges hyperedgeWeight
                  (positiveSupport height) +
              hypergraphFunctional hyperedges hyperedgeWeight remainder ≤
            (positiveSupport height).inf' hsupport height *
                (density * weightedVertexMass vertexWeight
                  (positiveSupport height)) +
              density * graphVertexFunctional vertexWeight remainder :=
            add_le_add hlayer hinduction
          _ = density *
              ((positiveSupport height).inf' hsupport height *
                  (∑ i ∈ positiveSupport height, vertexWeight i) +
                graphVertexFunctional vertexWeight remainder) := by
            unfold weightedVertexMass
            ring
      · have hzero : ∀ i, height i = 0 := by
          intro i
          have hnot : ¬ 0 < height i := by
            intro hi
            apply hsupport
            exact ⟨i, by simpa [positiveSupport] using hi⟩
          exact le_antisymm (le_of_not_gt hnot) (hheight i)
        simp [hypergraphFunctional, graphVertexFunctional,
          hyperedgeMinimum, hzero]

/-- Todo prior é limitado pela densidade hipergrafica máxima. -/
theorem hypergraphFunctional_prior_le_maximum {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight prior : ι → ℝ)
    (hvertex : ∀ i, 0 < vertexWeight i)
    (hprior : POM.IsPrior prior)
    (hnonempty : ∀ hyperedge ∈ hyperedges, hyperedge.Nonempty) :
    hypergraphFunctional hyperedges hyperedgeWeight
        (priorHeight vertexWeight prior) ≤
      maximumWeightedHypergraphDensity
        hyperedges hyperedgeWeight vertexWeight := by
  have hheight : ∀ i, 0 ≤ priorHeight vertexWeight prior i := by
    intro i
    exact div_nonneg (hprior.1 i) (le_of_lt (hvertex i))
  have hcoarea := hypergraphFunctional_le_density
    hyperedges hyperedgeWeight vertexWeight
    (priorHeight vertexWeight prior)
    (maximumWeightedHypergraphDensity
      hyperedges hyperedgeWeight vertexWeight)
    hheight hnonempty
    (inducedHyperedgeWeight_le_maximum_mul_mass
      hyperedges hyperedgeWeight vertexWeight hvertex hnonempty)
  rw [graphVertexFunctional_priorHeight vertexWeight prior hvertex,
    hprior.2, mul_one] at hcoarea
  exact hcoarea

/-- O mínimo numa hiperaresta sob o prior ponderado uniforme é a altura
comum quando ela está contida no conjunto escolhido, e zero caso contrário. -/
theorem hyperedgeMinimum_weightedUniformPrior {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (vertexWeight : ι → ℝ) (vertices hyperedge : Finset ι)
    (hvertex : ∀ i, 0 < vertexWeight i)
    (hvertices : vertices.Nonempty) (hhyperedge : hyperedge.Nonempty) :
    hyperedgeMinimum
        (priorHeight vertexWeight
          (weightedUniformPrior vertexWeight vertices)) hyperedge =
      if hyperedge ⊆ vertices then
        (weightedVertexMass vertexWeight vertices)⁻¹ else 0 := by
  classical
  have hmass := weightedVertexMass_pos
    vertexWeight vertices hvertex hvertices
  by_cases hsubset : hyperedge ⊆ vertices
  · rw [if_pos hsubset]
    unfold hyperedgeMinimum
    simp only [hhyperedge, dite_true]
    apply Finset.inf'_eq_of_forall
    intro i hi
    rw [priorHeight_weightedUniformPrior
      vertexWeight vertices hvertex i]
    simp [hsubset hi]
  · rw [if_neg hsubset]
    obtain ⟨i, hi, hiOutside⟩ := Finset.not_subset.mp hsubset
    unfold hyperedgeMinimum
    simp only [hhyperedge, dite_true]
    apply le_antisymm
    · have hle := Finset.inf'_le
        (priorHeight vertexWeight
          (weightedUniformPrior vertexWeight vertices)) hi
      rw [priorHeight_weightedUniformPrior
        vertexWeight vertices hvertex i] at hle
      simpa [hiOutside] using hle
    · apply Finset.le_inf' hhyperedge
      intro j hj
      rw [priorHeight_weightedUniformPrior
        vertexWeight vertices hvertex j]
      split_ifs
      · exact inv_nonneg.mpr hmass.le
      · exact le_rfl

/-- O prior ponderado uniforme atinge exatamente a densidade do conjunto no
funcional hipergrafico. -/
theorem hypergraphFunctional_weightedUniformPrior {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (vertices : Finset ι)
    (hvertex : ∀ i, 0 < vertexWeight i)
    (hvertices : vertices.Nonempty)
    (hnonempty : ∀ hyperedge ∈ hyperedges, hyperedge.Nonempty) :
    hypergraphFunctional hyperedges hyperedgeWeight
        (priorHeight vertexWeight
          (weightedUniformPrior vertexWeight vertices)) =
      weightedInducedHypergraphDensity
        hyperedges hyperedgeWeight vertexWeight vertices := by
  classical
  have hmass := weightedVertexMass_pos
    vertexWeight vertices hvertex hvertices
  unfold hypergraphFunctional weightedInducedHypergraphDensity
    inducedHyperedgeWeight
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro hyperedge hhyperedge
  rw [hyperedgeMinimum_weightedUniformPrior
    vertexWeight vertices hyperedge hvertex hvertices
    (hnonempty hyperedge hhyperedge)]
  by_cases hsubset : hyperedge ⊆ vertices
  · simp [inducedHyperedgeWeight, hsubset, div_eq_mul_inv]
  · simp [inducedHyperedgeWeight, hsubset]

/-- Igualdade exata entre densidade hipergrafica máxima e máximo do
funcional sobre priors. -/
theorem maximumWeightedHypergraphDensity_dual_exact {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (hvertex : ∀ i, 0 < vertexWeight i)
    (hnonempty : ∀ hyperedge ∈ hyperedges, hyperedge.Nonempty) :
    (∀ prior : ι → ℝ, POM.IsPrior prior →
      hypergraphFunctional hyperedges hyperedgeWeight
          (priorHeight vertexWeight prior) ≤
        maximumWeightedHypergraphDensity
          hyperedges hyperedgeWeight vertexWeight) ∧
    ∃ prior : ι → ℝ, POM.IsPrior prior ∧
      hypergraphFunctional hyperedges hyperedgeWeight
          (priorHeight vertexWeight prior) =
        maximumWeightedHypergraphDensity
          hyperedges hyperedgeWeight vertexWeight := by
  classical
  let family := nonemptyVertexSets ι
  have hfamily : family.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨{i}, by simp [family, nonemptyVertexSets]⟩
  obtain ⟨vertices, hverticesFamily, hmaximum⟩ :=
    Finset.exists_mem_eq_sup' hfamily
      (weightedInducedHypergraphDensity
        hyperedges hyperedgeWeight vertexWeight)
  have hvertices : vertices.Nonempty := by
    simpa [family, nonemptyVertexSets] using hverticesFamily
  refine ⟨?_, weightedUniformPrior vertexWeight vertices,
    weightedUniformPrior_isPrior vertexWeight vertices hvertex hvertices, ?_⟩
  · intro prior hprior
    exact hypergraphFunctional_prior_le_maximum
      hyperedges hyperedgeWeight vertexWeight prior
      hvertex hprior hnonempty
  · rw [hypergraphFunctional_weightedUniformPrior
      hyperedges hyperedgeWeight vertexWeight vertices
      hvertex hvertices hnonempty]
    exact hmaximum.symm

/-- Versão localizada do argumento hipergrafico de camadas. -/
theorem hypergraphFunctional_le_density_on_support {ι : Type*}
    [Fintype ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight height : ι → ℝ) (density : ℝ)
    (allowed : Finset ι)
    (hheight : ∀ i, 0 ≤ height i)
    (hnonempty : ∀ hyperedge ∈ hyperedges, hyperedge.Nonempty)
    (hallowed : positiveSupport height ⊆ allowed)
    (hbound : ∀ vertices : Finset ι, vertices ⊆ allowed →
      inducedHyperedgeWeight hyperedges hyperedgeWeight vertices ≤
        density * weightedVertexMass vertexWeight vertices) :
    hypergraphFunctional hyperedges hyperedgeWeight height ≤
      density * graphVertexFunctional vertexWeight height := by
  classical
  generalize hmeasure : (positiveSupport height).card = measure
  induction measure using Nat.strong_induction_on generalizing height with
  | h measure ih =>
      by_cases hsupport : (positiveSupport height).Nonempty
      · let remainder := peelPositiveLayer height
        have hremainderNonneg : ∀ i, 0 ≤ remainder i :=
          peelPositiveLayer_nonneg height hheight
        have hstrict : positiveSupport remainder ⊂ positiveSupport height :=
          peelPositiveLayer_support_ssubset height hheight hsupport
        have hremainderAllowed : positiveSupport remainder ⊆ allowed :=
          hstrict.subset.trans hallowed
        have hcard : (positiveSupport remainder).card < measure := by
          rw [← hmeasure]
          exact Finset.card_lt_card hstrict
        have hinduction := ih (positiveSupport remainder).card hcard
          remainder hremainderNonneg hremainderAllowed rfl
        have hdelta : 0 ≤
            (positiveSupport height).inf' hsupport height :=
          (positiveLayer_pos height hsupport).le
        have hlayer := mul_le_mul_of_nonneg_left
          (hbound (positiveSupport height) hallowed) hdelta
        rw [hypergraphFunctional_peel hyperedges hyperedgeWeight
          height hheight hnonempty hsupport,
          graphVertexFunctional_peel vertexWeight height hheight hsupport]
        calc
          (positiveSupport height).inf' hsupport height *
                inducedHyperedgeWeight hyperedges hyperedgeWeight
                  (positiveSupport height) +
              hypergraphFunctional hyperedges hyperedgeWeight remainder ≤
            (positiveSupport height).inf' hsupport height *
                (density * weightedVertexMass vertexWeight
                  (positiveSupport height)) +
              density * graphVertexFunctional vertexWeight remainder :=
            add_le_add hlayer hinduction
          _ = density *
              ((positiveSupport height).inf' hsupport height *
                  (∑ i ∈ positiveSupport height, vertexWeight i) +
                graphVertexFunctional vertexWeight remainder) := by
            unfold weightedVertexMass
            ring
      · have hzero : ∀ i, height i = 0 := by
          intro i
          have hnot : ¬ 0 < height i := by
            intro hi
            apply hsupport
            exact ⟨i, by simpa [positiveSupport] using hi⟩
          exact le_antisymm (le_of_not_gt hnot) (hheight i)
        simp [hypergraphFunctional, graphVertexFunctional,
          hyperedgeMinimum, hzero]

/-- Densidade hipergrafica máxima em conjuntos de tamanho no máximo `k`. -/
noncomputable def maximumWeightedHypergraphDensityUpTo {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  (nonemptyVertexSetsUpTo ι k).sup'
    (by
      classical
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨{i}, by simp [nonemptyVertexSetsUpTo, hk]⟩)
    (weightedInducedHypergraphDensity
      hyperedges hyperedgeWeight vertexWeight)

theorem weightedInducedHypergraphDensity_le_maximumUpTo {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (vertices : Finset ι) (hvertices : vertices.Nonempty)
    (hcard : vertices.card ≤ k) :
    weightedInducedHypergraphDensity
        hyperedges hyperedgeWeight vertexWeight vertices ≤
      maximumWeightedHypergraphDensityUpTo
        hyperedges hyperedgeWeight vertexWeight k hk := by
  classical
  unfold maximumWeightedHypergraphDensityUpTo
  apply Finset.le_sup'
  simp [nonemptyVertexSetsUpTo, hvertices, hcard]

theorem inducedHyperedgeWeight_le_maximumUpTo_mul_mass {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (hvertex : ∀ i, 0 < vertexWeight i)
    (hnonempty : ∀ hyperedge ∈ hyperedges, hyperedge.Nonempty)
    (k : ℕ) (hk : 1 ≤ k) (vertices : Finset ι)
    (hcard : vertices.card ≤ k) :
    inducedHyperedgeWeight hyperedges hyperedgeWeight vertices ≤
      maximumWeightedHypergraphDensityUpTo
          hyperedges hyperedgeWeight vertexWeight k hk *
        weightedVertexMass vertexWeight vertices := by
  classical
  by_cases hvertices : vertices.Nonempty
  · have hmass := weightedVertexMass_pos
      vertexWeight vertices hvertex hvertices
    exact (div_le_iff₀ hmass).1
      (weightedInducedHypergraphDensity_le_maximumUpTo
        hyperedges hyperedgeWeight vertexWeight k hk
        vertices hvertices hcard)
  · have hempty : vertices = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hvertices
    subst vertices
    have hzero : inducedHyperedgeWeight hyperedges hyperedgeWeight ∅ = 0 := by
      unfold inducedHyperedgeWeight
      apply Finset.sum_eq_zero
      intro hyperedge hhyperedge
      have hnot : ¬ hyperedge ⊆ (∅ : Finset ι) := by
        intro hsubset
        obtain ⟨i, hi⟩ := hnonempty hyperedge hhyperedge
        simpa using hsubset hi
      simp [hnot]
    simp [hzero, weightedVertexMass]

theorem exists_maximumWeightedHypergraphDensityUpTo_set {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ vertices : Finset ι,
      vertices.Nonempty ∧ vertices.card ≤ k ∧
      weightedInducedHypergraphDensity
          hyperedges hyperedgeWeight vertexWeight vertices =
        maximumWeightedHypergraphDensityUpTo
          hyperedges hyperedgeWeight vertexWeight k hk := by
  classical
  let family := nonemptyVertexSetsUpTo ι k
  have hfamily : family.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨{i}, by simp [family, nonemptyVertexSetsUpTo, hk]⟩
  obtain ⟨vertices, hvertices, hmaximum⟩ :=
    Finset.exists_mem_eq_sup' hfamily
      (weightedInducedHypergraphDensity
        hyperedges hyperedgeWeight vertexWeight)
  have hadmissible : vertices.Nonempty ∧ vertices.card ≤ k := by
    simpa [family, nonemptyVertexSetsUpTo] using hvertices
  exact ⟨vertices, hadmissible.1, hadmissible.2, hmaximum.symm⟩

/-- Forma cardinal exata da identidade hipergrafica. -/
theorem maximumWeightedHypergraphDensityUpTo_sparseDual_exact {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (hvertex : ∀ i, 0 < vertexWeight i)
    (hnonempty : ∀ hyperedge ∈ hyperedges, hyperedge.Nonempty)
    (k : ℕ) (hk : 1 ≤ k) :
    (∀ prior : ι → ℝ, POM.IsPrior prior →
      (POM.priorSupport prior).card ≤ k →
      hypergraphFunctional hyperedges hyperedgeWeight
          (priorHeight vertexWeight prior) ≤
        maximumWeightedHypergraphDensityUpTo
          hyperedges hyperedgeWeight vertexWeight k hk) ∧
    ∃ prior : ι → ℝ,
      POM.IsPrior prior ∧
      (POM.priorSupport prior).card ≤ k ∧
      hypergraphFunctional hyperedges hyperedgeWeight
          (priorHeight vertexWeight prior) =
        maximumWeightedHypergraphDensityUpTo
          hyperedges hyperedgeWeight vertexWeight k hk := by
  classical
  let density := maximumWeightedHypergraphDensityUpTo
    hyperedges hyperedgeWeight vertexWeight k hk
  have hupper : ∀ prior : ι → ℝ, POM.IsPrior prior →
      (POM.priorSupport prior).card ≤ k →
      hypergraphFunctional hyperedges hyperedgeWeight
          (priorHeight vertexWeight prior) ≤ density := by
    intro prior hprior hcard
    have hheight : ∀ i, 0 ≤ priorHeight vertexWeight prior i := by
      intro i
      exact div_nonneg (hprior.1 i) (le_of_lt (hvertex i))
    have hsupport : positiveSupport (priorHeight vertexWeight prior) ⊆
        POM.priorSupport prior := by
      intro i hi
      have hpositive : 0 < priorHeight vertexWeight prior i := by
        simpa [positiveSupport] using hi
      have hpriorPositive : 0 < prior i := by
        rcases div_pos_iff.mp hpositive with hpos | hneg
        · exact hpos.1
        · exact False.elim ((not_lt_of_ge (le_of_lt (hvertex i))) hneg.2)
      simp [POM.priorSupport, ne_of_gt hpriorPositive]
    have hbound : ∀ vertices : Finset ι,
        vertices ⊆ POM.priorSupport prior →
        inducedHyperedgeWeight hyperedges hyperedgeWeight vertices ≤
          density * weightedVertexMass vertexWeight vertices := by
      intro vertices hvertices
      have hverticesCard : vertices.card ≤ k :=
        (Finset.card_le_card hvertices).trans hcard
      exact inducedHyperedgeWeight_le_maximumUpTo_mul_mass
        hyperedges hyperedgeWeight vertexWeight hvertex hnonempty
        k hk vertices hverticesCard
    have hcoarea := hypergraphFunctional_le_density_on_support
      hyperedges hyperedgeWeight vertexWeight
      (priorHeight vertexWeight prior) density
      (POM.priorSupport prior) hheight hnonempty hsupport hbound
    rw [graphVertexFunctional_priorHeight vertexWeight prior hvertex,
      hprior.2, mul_one] at hcoarea
    exact hcoarea
  obtain ⟨vertices, hvertices, hverticesCard, hmaximum⟩ :=
    exists_maximumWeightedHypergraphDensityUpTo_set
      hyperedges hyperedgeWeight vertexWeight k hk
  let prior := weightedUniformPrior vertexWeight vertices
  have hprior : POM.IsPrior prior :=
    weightedUniformPrior_isPrior vertexWeight vertices
      hvertex hvertices
  have hsupportSubset : POM.priorSupport prior ⊆ vertices := by
    intro i hi
    have hne : prior i ≠ 0 := by
      simpa [POM.priorSupport] using hi
    by_cases hiVertices : i ∈ vertices
    · exact hiVertices
    · exfalso
      apply hne
      simp [prior, weightedUniformPrior, hiVertices]
  have hsupportCard : (POM.priorSupport prior).card ≤ k :=
    (Finset.card_le_card hsupportSubset).trans hverticesCard
  have hvalue :
      hypergraphFunctional hyperedges hyperedgeWeight
          (priorHeight vertexWeight prior) = density := by
    rw [hypergraphFunctional_weightedUniformPrior
      hyperedges hyperedgeWeight vertexWeight vertices
      hvertex hvertices hnonempty,
      hmaximum]
  exact ⟨hupper, prior, hprior, hsupportCard, hvalue⟩

end PerfisMinimax
