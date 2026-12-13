import PerfisMinimax.GrafosPonderados
import POM.KernelFinito

namespace PerfisMinimax

/-!
Representação gráfica do funcional dual pareado. O argumento de camadas é
formalizado por descida finita do suporte positivo, sem recorrer a integração.
-/

/-- Funcional pareado de um grafo ponderado avaliado em alturas de vértices. -/
noncomputable def graphPairFunctional {ι : Type*}
    (edges : Finset (ι × ι)) (weight : ι × ι → ℝ)
    (height : ι → ℝ) : ℝ :=
  ∑ edge ∈ edges, weight edge * min (height edge.1) (height edge.2)

/-- Funcional linear dos vértices. -/
noncomputable def graphVertexFunctional {ι : Type*} [Fintype ι]
    (vertexWeight height : ι → ℝ) : ℝ :=
  ∑ i, vertexWeight i * height i

/-- Alturas restantes depois de remover a menor camada positiva. -/
noncomputable def peelPositiveLayer {ι : Type*} [Fintype ι]
    (height : ι → ℝ) : ι → ℝ := by
  classical
  let support := positiveSupport height
  if hsupport : support.Nonempty then
    let δ := support.inf' hsupport height
    exact fun i => if i ∈ support then height i - δ else 0
  else exact fun _ => 0

/-- A menor camada positiva é estritamente positiva. -/
theorem positiveLayer_pos {ι : Type*} [Fintype ι]
    (height : ι → ℝ) (hsupport : (positiveSupport height).Nonempty) :
    0 < (positiveSupport height).inf' hsupport height := by
  obtain ⟨i, hi, hmin⟩ :=
    Finset.exists_mem_eq_inf' hsupport height
  rw [hmin]
  simpa [positiveSupport] using hi

/-- A remoção da camada mínima preserva não negatividade. -/
theorem peelPositiveLayer_nonneg {ι : Type*} [Fintype ι]
    (height : ι → ℝ) (hheight : ∀ i, 0 ≤ height i) :
    ∀ i, 0 ≤ peelPositiveLayer height i := by
  classical
  intro i
  by_cases hsupport : (positiveSupport height).Nonempty
  · by_cases hi : i ∈ positiveSupport height
    · simp only [peelPositiveLayer, dif_pos hsupport, if_pos hi]
      exact sub_nonneg.mpr (Finset.inf'_le height hi)
    · simp [peelPositiveLayer, hsupport, hi]
  · simp [peelPositiveLayer, hsupport]

/-- Quando o suporte é não vazio, remover a menor camada elimina ao menos
um vértice positivo e não cria vértices novos. -/
theorem peelPositiveLayer_support_ssubset {ι : Type*} [Fintype ι]
    (height : ι → ℝ) (hheight : ∀ i, 0 ≤ height i)
    (hsupport : (positiveSupport height).Nonempty) :
    positiveSupport (peelPositiveLayer height) ⊂
      positiveSupport height := by
  classical
  let support := positiveSupport height
  let δ := support.inf' (by simpa [support] using hsupport) height
  obtain ⟨minimum, hminimum, hminimumEq⟩ :=
    Finset.exists_mem_eq_inf'
      (by simpa [support] using hsupport) height
  have hsubset : positiveSupport (peelPositiveLayer height) ⊆ support := by
    intro i hi
    have hpositive : 0 < peelPositiveLayer height i := by
      simpa [positiveSupport] using hi
    by_contra hinot
    have hzero : peelPositiveLayer height i = 0 := by
      simp [peelPositiveLayer, hsupport, support, hinot]
    linarith
  have hminimumNot : minimum ∉ positiveSupport (peelPositiveLayer height) := by
    have hzero : peelPositiveLayer height minimum = 0 := by
      simp only [peelPositiveLayer, dif_pos hsupport]
      rw [if_pos (by simpa [support] using hminimum)]
      rw [hminimumEq]
      ring
    simp [positiveSupport, hzero]
  have hminimumSupport : minimum ∈ support := hminimum
  exact Finset.ssubset_iff_subset_ne.mpr
    ⟨hsubset, fun heq => hminimumNot (heq.symm ▸ hminimumSupport)⟩

/-- Identidade de uma camada para o funcional de vértices. -/
theorem graphVertexFunctional_peel {ι : Type*} [Fintype ι]
    (vertexWeight height : ι → ℝ) (hheight : ∀ i, 0 ≤ height i)
    (hsupport : (positiveSupport height).Nonempty) :
    graphVertexFunctional vertexWeight height =
      (positiveSupport height).inf' hsupport height *
          (∑ i ∈ positiveSupport height, vertexWeight i) +
        graphVertexFunctional vertexWeight (peelPositiveLayer height) := by
  classical
  let support := positiveSupport height
  let δ := support.inf' (by simpa [support] using hsupport) height
  have houtside : ∀ i, i ∉ support → height i = 0 := by
    intro i hi
    have hnot : ¬ 0 < height i := by
      simpa [support, positiveSupport] using hi
    exact le_antisymm (le_of_not_gt hnot) (hheight i)
  have hsupportSum :
      (∑ i ∈ support, vertexWeight i) =
        ∑ i, if i ∈ support then vertexWeight i else 0 := by
    rw [← Finset.sum_filter]
    simp
  change graphVertexFunctional vertexWeight height =
    δ * (∑ i ∈ support, vertexWeight i) +
      graphVertexFunctional vertexWeight (peelPositiveLayer height)
  unfold graphVertexFunctional
  rw [hsupportSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hisupport : i ∈ support
  · have hpeel : peelPositiveLayer height i = height i - δ := by
      simp [peelPositiveLayer, hsupport, support, δ, hisupport]
    rw [hpeel]
    simp only [Finset.mem_univ, hisupport, if_true]
    ring
  · have hzero := houtside i hisupport
    have hpeel : peelPositiveLayer height i = 0 := by
      simp [peelPositiveLayer, hsupport, support, hisupport]
    rw [hzero, hpeel]
    simp [hisupport]

/-- Identidade de uma camada para o funcional pareado. -/
theorem graphPairFunctional_peel {ι : Type*} [Fintype ι]
    (edges : Finset (ι × ι)) (weight : ι × ι → ℝ)
    (height : ι → ℝ) (hheight : ∀ i, 0 ≤ height i)
    (hsupport : (positiveSupport height).Nonempty) :
    graphPairFunctional edges weight height =
      (positiveSupport height).inf' hsupport height *
          inducedEdgeWeight edges weight (positiveSupport height) +
        graphPairFunctional edges weight (peelPositiveLayer height) := by
  classical
  let support := positiveSupport height
  let δ := support.inf' (by simpa [support] using hsupport) height
  have houtside : ∀ i, i ∉ support → height i = 0 := by
    intro i hi
    have hnot : ¬ 0 < height i := by
      simpa [support, positiveSupport] using hi
    exact le_antisymm (le_of_not_gt hnot) (hheight i)
  have hδle : ∀ i, i ∈ support → δ ≤ height i := by
    intro i hi
    exact Finset.inf'_le height hi
  change graphPairFunctional edges weight height =
    δ * inducedEdgeWeight edges weight support +
      graphPairFunctional edges weight (peelPositiveLayer height)
  unfold graphPairFunctional inducedEdgeWeight
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro edge hedge
  by_cases hboth : edge.1 ∈ support ∧ edge.2 ∈ support
  · have hpeelFirst : peelPositiveLayer height edge.1 =
        height edge.1 - δ := by
      simp [peelPositiveLayer, hsupport, support, δ, hboth.1]
    have hpeelSecond : peelPositiveLayer height edge.2 =
        height edge.2 - δ := by
      simp [peelPositiveLayer, hsupport, support, δ, hboth.2]
    have hminShift : min (height edge.1) (height edge.2) =
        δ + min (height edge.1 - δ) (height edge.2 - δ) := by
      rcases le_total (height edge.1) (height edge.2) with hle | hle
      · rw [min_eq_left hle, min_eq_left (sub_le_sub_right hle δ)]
        ring
      · rw [min_eq_right hle, min_eq_right (sub_le_sub_right hle δ)]
        ring
    rw [hpeelFirst, hpeelSecond, hminShift]
    simp [hboth]
    ring
  · have hzeroMin : min (height edge.1) (height edge.2) = 0 := by
      by_cases hfirst : edge.1 ∈ support
      · have hsecond : edge.2 ∉ support := fun hs => hboth ⟨hfirst, hs⟩
        rw [houtside edge.2 hsecond]
        exact min_eq_right (hheight edge.1)
      · rw [houtside edge.1 hfirst]
        exact min_eq_left (hheight edge.2)
    have hzeroPeel : min (peelPositiveLayer height edge.1)
        (peelPositiveLayer height edge.2) = 0 := by
      by_cases hfirst : edge.1 ∈ support
      · have hsecond : edge.2 ∉ support := fun hs => hboth ⟨hfirst, hs⟩
        have hz : peelPositiveLayer height edge.2 = 0 := by
          simp [peelPositiveLayer, hsupport, support, hsecond]
        rw [hz]
        exact min_eq_right (peelPositiveLayer_nonneg height hheight edge.1)
      · have hz : peelPositiveLayer height edge.1 = 0 := by
          simp [peelPositiveLayer, hsupport, support, hfirst]
        rw [hz]
        exact min_eq_left (peelPositiveLayer_nonneg height hheight edge.2)
    rw [hzeroMin, hzeroPeel]
    simp [hboth]

/-- Forma finita do argumento de camadas. Se toda subfamília tem peso de
arestas no máximo `density` vezes seu peso de vértices, o mesmo vale para
qualquer combinação de alturas não negativas. -/
theorem graphPairFunctional_le_density {ι : Type*} [Fintype ι]
    (edges : Finset (ι × ι)) (edgeWeight : ι × ι → ℝ)
    (vertexWeight height : ι → ℝ) (density : ℝ)
    (hheight : ∀ i, 0 ≤ height i)
    (hbound : ∀ vertices : Finset ι,
      inducedEdgeWeight edges edgeWeight vertices ≤
        density * ∑ i ∈ vertices, vertexWeight i) :
    graphPairFunctional edges edgeWeight height ≤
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
        have hδ : 0 ≤ (positiveSupport height).inf' hsupport height :=
          (positiveLayer_pos height hsupport).le
        have hlayer := mul_le_mul_of_nonneg_left
          (hbound (positiveSupport height)) hδ
        rw [graphPairFunctional_peel edges edgeWeight height hheight hsupport,
          graphVertexFunctional_peel vertexWeight height hheight hsupport]
        calc
          (positiveSupport height).inf' hsupport height *
                inducedEdgeWeight edges edgeWeight (positiveSupport height) +
              graphPairFunctional edges edgeWeight remainder ≤
            (positiveSupport height).inf' hsupport height *
                (density * ∑ i ∈ positiveSupport height, vertexWeight i) +
              density * graphVertexFunctional vertexWeight remainder :=
            add_le_add hlayer hinduction
          _ = density *
              ((positiveSupport height).inf' hsupport height *
                  (∑ i ∈ positiveSupport height, vertexWeight i) +
                graphVertexFunctional vertexWeight remainder) := by ring
      · have hzero : ∀ i, height i = 0 := by
          intro i
          have hnot : ¬ 0 < height i := by
            intro hi
            apply hsupport
            exact ⟨i, by simpa [positiveSupport] using hi⟩
          exact le_antisymm (le_of_not_gt hnot) (hheight i)
        simp [graphPairFunctional, graphVertexFunctional, hzero]

/-- Peso total dos vértices de uma subfamília. -/
noncomputable def weightedVertexMass {ι : Type*}
    (vertexWeight : ι → ℝ) (vertices : Finset ι) : ℝ :=
  ∑ i ∈ vertices, vertexWeight i

/-- Densidade ponderada de um subgrafo induzido. -/
noncomputable def weightedInducedDensity {ι : Type*}
    (edges : Finset (ι × ι)) (edgeWeight : ι × ι → ℝ)
    (vertexWeight : ι → ℝ) (vertices : Finset ι) : ℝ :=
  inducedEdgeWeight edges edgeWeight vertices /
    weightedVertexMass vertexWeight vertices

/-- Família de todos os conjuntos não vazios de vértices. -/
noncomputable def nonemptyVertexSets (ι : Type*) [Fintype ι] :
    Finset (Finset ι) := by
  classical
  exact Finset.univ.powerset.filter Finset.Nonempty

/-- Maior densidade ponderada induzida. -/
noncomputable def maximumWeightedDensity {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (edges : Finset (ι × ι)) (edgeWeight : ι × ι → ℝ)
    (vertexWeight : ι → ℝ) : ℝ :=
  (nonemptyVertexSets ι).sup'
    (by
      classical
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨{i}, by simp [nonemptyVertexSets]⟩)
    (weightedInducedDensity edges edgeWeight vertexWeight)

theorem weightedVertexMass_pos {ι : Type*}
    (vertexWeight : ι → ℝ) (vertices : Finset ι)
    (hvertex : ∀ i, 0 < vertexWeight i) (hvertices : vertices.Nonempty) :
    0 < weightedVertexMass vertexWeight vertices := by
  unfold weightedVertexMass
  exact Finset.sum_pos (fun i hi => hvertex i) hvertices

/-- Toda densidade induzida não vazia é limitada pela densidade máxima. -/
theorem weightedInducedDensity_le_maximum {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (edges : Finset (ι × ι)) (edgeWeight : ι × ι → ℝ)
    (vertexWeight : ι → ℝ) (vertices : Finset ι)
    (hvertices : vertices.Nonempty) :
    weightedInducedDensity edges edgeWeight vertexWeight vertices ≤
      maximumWeightedDensity edges edgeWeight vertexWeight := by
  classical
  unfold maximumWeightedDensity
  apply Finset.le_sup'
  simp [nonemptyVertexSets, hvertices]

/-- Forma multiplicativa da cota pela densidade máxima. -/
theorem inducedEdgeWeight_le_maximum_mul_mass {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (edges : Finset (ι × ι)) (edgeWeight : ι × ι → ℝ)
    (vertexWeight : ι → ℝ) (hvertex : ∀ i, 0 < vertexWeight i)
    (vertices : Finset ι) :
    inducedEdgeWeight edges edgeWeight vertices ≤
      maximumWeightedDensity edges edgeWeight vertexWeight *
        weightedVertexMass vertexWeight vertices := by
  classical
  by_cases hvertices : vertices.Nonempty
  · have hmass := weightedVertexMass_pos
      vertexWeight vertices hvertex hvertices
    exact (div_le_iff₀ hmass).1
      (weightedInducedDensity_le_maximum
        edges edgeWeight vertexWeight vertices hvertices)
  · have hempty : vertices = ∅ := Finset.not_nonempty_iff_eq_empty.mp hvertices
    subst vertices
    simp [inducedEdgeWeight, weightedVertexMass]

/-- Um prior é transformado em alturas pela divisão pelo peso de vértice. -/
noncomputable def priorHeight {ι : Type*}
    (vertexWeight prior : ι → ℝ) : ι → ℝ :=
  fun i => prior i / vertexWeight i

theorem graphVertexFunctional_priorHeight {ι : Type*} [Fintype ι]
    (vertexWeight prior : ι → ℝ) (hvertex : ∀ i, 0 < vertexWeight i) :
    graphVertexFunctional vertexWeight (priorHeight vertexWeight prior) =
      ∑ i, prior i := by
  classical
  unfold graphVertexFunctional priorHeight
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [ne_of_gt (hvertex i)]

/-- A densidade máxima é uma cota superior do funcional dual pareado de
todo prior. -/
theorem graphPairFunctional_prior_le_maximum {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (edges : Finset (ι × ι)) (edgeWeight : ι × ι → ℝ)
    (vertexWeight prior : ι → ℝ)
    (hvertex : ∀ i, 0 < vertexWeight i)
    (hprior : POM.IsPrior prior) :
    graphPairFunctional edges edgeWeight
        (priorHeight vertexWeight prior) ≤
      maximumWeightedDensity edges edgeWeight vertexWeight := by
  have hheight : ∀ i, 0 ≤ priorHeight vertexWeight prior i := by
    intro i
    exact div_nonneg (hprior.1 i) (le_of_lt (hvertex i))
  have hcoarea := graphPairFunctional_le_density
    edges edgeWeight vertexWeight (priorHeight vertexWeight prior)
    (maximumWeightedDensity edges edgeWeight vertexWeight)
    hheight
    (inducedEdgeWeight_le_maximum_mul_mass
      edges edgeWeight vertexWeight hvertex)
  rw [graphVertexFunctional_priorHeight vertexWeight prior hvertex,
    hprior.2, mul_one] at hcoarea
  exact hcoarea

/-- Prior proporcional aos pesos de vértice em um conjunto escolhido. -/
noncomputable def weightedUniformPrior {ι : Type*} [Fintype ι]
    (vertexWeight : ι → ℝ) (vertices : Finset ι) : ι → ℝ := by
  classical
  exact fun i => if i ∈ vertices then
    vertexWeight i / weightedVertexMass vertexWeight vertices else 0

theorem weightedUniformPrior_isPrior {ι : Type*} [Fintype ι]
    (vertexWeight : ι → ℝ) (vertices : Finset ι)
    (hvertex : ∀ i, 0 < vertexWeight i) (hvertices : vertices.Nonempty) :
    POM.IsPrior (weightedUniformPrior vertexWeight vertices) := by
  classical
  have hmass := weightedVertexMass_pos
    vertexWeight vertices hvertex hvertices
  constructor
  · intro i
    by_cases hi : i ∈ vertices
    · simp [weightedUniformPrior, hi,
        div_nonneg (le_of_lt (hvertex i)) (le_of_lt hmass)]
    · simp [weightedUniformPrior, hi]
  · unfold weightedUniformPrior
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← Finset.sum_div]
    simp only [weightedVertexMass]
    exact div_self (ne_of_gt hmass)

theorem priorHeight_weightedUniformPrior {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (vertexWeight : ι → ℝ) (vertices : Finset ι)
    (hvertex : ∀ i, 0 < vertexWeight i) (i : ι) :
    priorHeight vertexWeight (weightedUniformPrior vertexWeight vertices) i =
      if i ∈ vertices then
        (weightedVertexMass vertexWeight vertices)⁻¹ else 0 := by
  classical
  by_cases hi : i ∈ vertices
  · simp only [priorHeight, weightedUniformPrior, hi, if_true]
    rw [div_div, div_eq_mul_inv, mul_inv_rev,
      ← mul_assoc, mul_inv_cancel₀ (ne_of_gt (hvertex i)), one_mul]
  · simp [priorHeight, weightedUniformPrior, hi]

/-- O prior ponderado uniforme em `vertices` atinge exatamente a densidade
desse conjunto no funcional pareado. -/
theorem graphPairFunctional_weightedUniformPrior {ι : Type*}
    [Fintype ι]
    (edges : Finset (ι × ι)) (edgeWeight : ι × ι → ℝ)
    (vertexWeight : ι → ℝ) (vertices : Finset ι)
    (hvertex : ∀ i, 0 < vertexWeight i) (hvertices : vertices.Nonempty) :
    graphPairFunctional edges edgeWeight
        (priorHeight vertexWeight
          (weightedUniformPrior vertexWeight vertices)) =
      weightedInducedDensity edges edgeWeight vertexWeight vertices := by
  classical
  have hmass := weightedVertexMass_pos
    vertexWeight vertices hvertex hvertices
  unfold graphPairFunctional weightedInducedDensity inducedEdgeWeight
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro edge hedge
  rw [priorHeight_weightedUniformPrior vertexWeight vertices hvertex,
    priorHeight_weightedUniformPrior vertexWeight vertices hvertex]
  by_cases hboth : edge.1 ∈ vertices ∧ edge.2 ∈ vertices
  · simp [hboth, div_eq_mul_inv]
  · by_cases hfirst : edge.1 ∈ vertices
    · have hsecond : edge.2 ∉ vertices := fun hs => hboth ⟨hfirst, hs⟩
      simp [hfirst, hsecond, hboth, inv_nonneg.mpr (le_of_lt hmass)]
    · by_cases hsecond : edge.2 ∈ vertices
      · have hinv : 0 ≤ (weightedVertexMass vertexWeight vertices)⁻¹ :=
          inv_nonneg.mpr (le_of_lt hmass)
        simp only [hfirst, hsecond, hboth, and_false, if_false, if_true]
        rw [min_eq_left hinv]
        simp
      · simp [hfirst, hsecond, hboth]

/-- Igualdade exata entre a densidade máxima e o máximo do funcional dual
pareado sobre o simplex de priors. -/
theorem maximumWeightedDensity_dual_exact {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (edges : Finset (ι × ι)) (edgeWeight : ι × ι → ℝ)
    (vertexWeight : ι → ℝ) (hvertex : ∀ i, 0 < vertexWeight i) :
    (∀ prior : ι → ℝ, POM.IsPrior prior →
      graphPairFunctional edges edgeWeight
        (priorHeight vertexWeight prior) ≤
          maximumWeightedDensity edges edgeWeight vertexWeight) ∧
    ∃ prior : ι → ℝ, POM.IsPrior prior ∧
      graphPairFunctional edges edgeWeight
        (priorHeight vertexWeight prior) =
          maximumWeightedDensity edges edgeWeight vertexWeight := by
  classical
  let family := nonemptyVertexSets ι
  have hfamily : family.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨{i}, by simp [family, nonemptyVertexSets]⟩
  obtain ⟨vertices, hverticesFamily, hmax⟩ :=
    Finset.exists_mem_eq_sup' hfamily
      (weightedInducedDensity edges edgeWeight vertexWeight)
  have hvertices : vertices.Nonempty := by
    simpa [family, nonemptyVertexSets] using hverticesFamily
  refine ⟨?_, weightedUniformPrior vertexWeight vertices,
    weightedUniformPrior_isPrior vertexWeight vertices hvertex hvertices, ?_⟩
  · intro prior hprior
    exact graphPairFunctional_prior_le_maximum
      edges edgeWeight vertexWeight prior hvertex hprior
  · rw [graphPairFunctional_weightedUniformPrior
      edges edgeWeight vertexWeight vertices hvertex hvertices]
    exact hmax.symm

end PerfisMinimax
