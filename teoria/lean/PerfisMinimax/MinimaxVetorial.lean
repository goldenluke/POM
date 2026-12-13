import PerfisMinimax.BayesVetorial
import PerfisMinimax.ConstrucaoVetorial
import POM.MinimaxFinito

namespace PerfisMinimax

open Polynomial

/-!
Fechamento minimax da construção hipergáfica vetorial.

Cada coluna compartilhada é colocada em uma forma normal simplex: sua massa
de resíduo é distribuída de modo não negativo entre os vértices da
hiperaresta. Esse domínio é convexo e compacto. A forma normal permite aplicar
o teorema minimax convexo finito já provado e identificar o valor primal com a
densidade hipergáfica máxima.
-/

/-- Uma alocação atribui uma coordenada real a cada par hiperaresta--vértice. -/
abbrev HypergraphAllocation {ι : Type*}
    (hyperedges : Finset (Finset ι)) := hyperedges → ι → ℝ

/-- Forma normal simplex de cada coluna: coordenadas não negativas, nulas fora
da hiperaresta, e soma unitária dentro dela. -/
def IsHypergraphAllocation {ι : Type*} [Fintype ι]
    (hyperedges : Finset (Finset ι))
    (allocation : HypergraphAllocation hyperedges) : Prop :=
  (∀ edge i, 0 ≤ allocation edge i) ∧
  (∀ edge i, i ∉ edge.val → allocation edge i = 0) ∧
  ∀ edge, ∑ i ∈ edge.val, allocation edge i = 1

/-- Perda de uma linha na forma normal por alocações. -/
noncomputable def hypergraphAllocationRowLoss {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight : ι → ℝ)
    (allocation : HypergraphAllocation hyperedges) (i : ι) : ℝ :=
  ∑ edge : hyperedges,
    (hyperedgeWeight edge.val / vertexWeight i) * allocation edge i

/-- Perda de Bayes da forma normal por alocações. -/
noncomputable def hypergraphAllocationBayesLoss {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight prior : ι → ℝ)
    (allocation : HypergraphAllocation hyperedges) : ℝ :=
  ∑ i, prior i * hypergraphAllocationRowLoss hyperedges
    hyperedgeWeight vertexWeight allocation i

/-- A perda por linha é contínua nas coordenadas da alocação. -/
theorem hypergraphAllocationRowLoss_continuous {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight : ι → ℝ) (i : ι) :
    Continuous (fun allocation : HypergraphAllocation hyperedges =>
      hypergraphAllocationRowLoss hyperedges hyperedgeWeight
        vertexWeight allocation i) := by
  classical
  unfold hypergraphAllocationRowLoss
  apply continuous_finset_sum
  intro edge hedge
  exact continuous_const.mul
    ((continuous_apply i).comp (continuous_apply edge))

/-- A perda por linha é afim na alocação. -/
theorem hypergraphAllocationRowLoss_affine {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight : ι → ℝ)
    (x y : ℝ) (left right : HypergraphAllocation hyperedges) (i : ι) :
    hypergraphAllocationRowLoss hyperedges hyperedgeWeight vertexWeight
        (x • left + y • right) i =
      x * hypergraphAllocationRowLoss hyperedges hyperedgeWeight
          vertexWeight left i +
        y * hypergraphAllocationRowLoss hyperedges hyperedgeWeight
          vertexWeight right i := by
  classical
  unfold hypergraphAllocationRowLoss
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro edge hedge
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- O domínio das alocações simplex é convexo. -/
theorem hypergraphAllocationDomain_convex {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) :
    Convex ℝ {allocation : HypergraphAllocation hyperedges |
      IsHypergraphAllocation hyperedges allocation} := by
  classical
  intro left hleft right hright x y hx hy hxy
  rcases hleft with ⟨hleftNonneg, hleftOutside, hleftSum⟩
  rcases hright with ⟨hrightNonneg, hrightOutside, hrightSum⟩
  refine ⟨?_, ?_, ?_⟩
  · intro edge i
    change 0 ≤ x * left edge i + y * right edge i
    exact add_nonneg
      (mul_nonneg hx (hleftNonneg edge i))
      (mul_nonneg hy (hrightNonneg edge i))
  · intro edge i hi
    simp [hleftOutside edge i hi, hrightOutside edge i hi]
  · intro edge
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hleftSum edge, hrightSum edge]
    linarith

/-- O domínio das alocações simplex é fechado no espaço ambiente finito. -/
theorem hypergraphAllocationDomain_closed {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) :
    IsClosed {allocation : HypergraphAllocation hyperedges |
      IsHypergraphAllocation hyperedges allocation} := by
  classical
  let coordinate := fun (edge : hyperedges) (i : ι) =>
    (continuous_apply i).comp
      (continuous_apply edge : Continuous
        (fun allocation : HypergraphAllocation hyperedges => allocation edge))
  have hnonnegative : IsClosed
      {allocation : HypergraphAllocation hyperedges |
        ∀ edge i, 0 ≤ allocation edge i} := by
    rw [show {allocation : HypergraphAllocation hyperedges |
        ∀ edge i, 0 ≤ allocation edge i} =
      ⋂ edge, ⋂ i, {allocation | 0 ≤ allocation edge i} by
        ext allocation
        simp]
    apply isClosed_iInter
    intro edge
    apply isClosed_iInter
    intro i
    exact isClosed_le continuous_const (coordinate edge i)
  have houtside : IsClosed
      {allocation : HypergraphAllocation hyperedges |
        ∀ edge i, i ∉ edge.val → allocation edge i = 0} := by
    rw [show {allocation : HypergraphAllocation hyperedges |
        ∀ edge i, i ∉ edge.val → allocation edge i = 0} =
      ⋂ edge, ⋂ i,
        {allocation | i ∉ edge.val → allocation edge i = 0} by
          ext allocation
          simp]
    apply isClosed_iInter
    intro edge
    apply isClosed_iInter
    intro i
    by_cases hi : i ∈ edge.val
    · simpa [hi] using
        (isClosed_univ : IsClosed
          (Set.univ : Set (HypergraphAllocation hyperedges)))
    · simpa [hi] using
        isClosed_eq (coordinate edge i) continuous_const
  have hsums : IsClosed
      {allocation : HypergraphAllocation hyperedges |
        ∀ edge, ∑ i ∈ edge.val, allocation edge i = 1} := by
    rw [show {allocation : HypergraphAllocation hyperedges |
        ∀ edge, ∑ i ∈ edge.val, allocation edge i = 1} =
      ⋂ edge, {allocation |
        ∑ i ∈ edge.val, allocation edge i = 1} by
          ext allocation
          simp]
    apply isClosed_iInter
    intro edge
    apply isClosed_eq
    · apply continuous_finset_sum
      intro i hi
      exact coordinate edge i
    · exact continuous_const
  rw [show {allocation : HypergraphAllocation hyperedges |
      IsHypergraphAllocation hyperedges allocation} =
    {allocation | ∀ edge i, 0 ≤ allocation edge i} ∩
      {allocation | ∀ edge i, i ∉ edge.val → allocation edge i = 0} ∩
      {allocation | ∀ edge, ∑ i ∈ edge.val, allocation edge i = 1} by
        ext allocation
        simp [IsHypergraphAllocation, and_assoc]]
  exact (hnonnegative.inter houtside).inter hsums

/-- Toda coordenada de uma alocação simplex pertence a `[0,1]`. -/
theorem hypergraphAllocation_coordinate_mem_unitInterval {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (allocation : HypergraphAllocation hyperedges)
    (hallocation : IsHypergraphAllocation hyperedges allocation)
    (edge : hyperedges) (i : ι) :
    allocation edge i ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨hallocation.1 edge i, ?_⟩
  by_cases hi : i ∈ edge.val
  · have hle : allocation edge i ≤
        ∑ j ∈ edge.val, allocation edge j := by
      exact Finset.single_le_sum
        (fun j hj => hallocation.1 edge j) hi
    rw [hallocation.2.2 edge] at hle
    exact hle
  · rw [hallocation.2.1 edge i hi]
    norm_num

/-- O domínio das alocações simplex é compacto. -/
theorem hypergraphAllocationDomain_compact {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) :
    IsCompact {allocation : HypergraphAllocation hyperedges |
      IsHypergraphAllocation hyperedges allocation} := by
  classical
  let box : Set (HypergraphAllocation hyperedges) :=
    Set.Icc (fun _ _ => (0 : ℝ)) (fun _ _ => 1)
  have hbox : IsCompact box := isCompact_Icc
  apply IsCompact.of_isClosed_subset hbox
    (hypergraphAllocationDomain_closed hyperedges)
  intro allocation hallocation
  change (fun _ _ => (0 : ℝ)) ≤ allocation ∧
    allocation ≤ (fun _ _ => 1)
  constructor
  · intro edge i
    exact (hypergraphAllocation_coordinate_mem_unitInterval
      hyperedges allocation hallocation edge i).1
  · intro edge i
    exact (hypergraphAllocation_coordinate_mem_unitInterval
      hyperedges allocation hallocation edge i).2

/-- Se todas as hiperarestas são não vazias, o domínio simplex é não vazio. -/
theorem hypergraphAllocationDomain_nonempty {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hnonempty : ∀ edge ∈ hyperedges, edge.Nonempty) :
    Set.Nonempty {allocation : HypergraphAllocation hyperedges |
      IsHypergraphAllocation hyperedges allocation} := by
  classical
  let allocation : HypergraphAllocation hyperedges := fun edge i =>
    if i ∈ edge.val then (edge.val.card : ℝ)⁻¹ else 0
  refine ⟨allocation, ?_, ?_, ?_⟩
  · intro edge i
    dsimp [allocation]
    split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  · intro edge i hi
    simp [allocation, hi]
  · intro edge
    have hedge : edge.val.Nonempty := hnonempty edge.val edge.property
    have hcard : (edge.val.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr hedge)
    simp [allocation, hcard]

/-- As perdas por linha são convexas no domínio das alocações. -/
theorem hypergraphAllocationRowLoss_convexOn {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight : ι → ℝ)
    (i : ι) :
    ConvexOn ℝ
      {allocation : HypergraphAllocation hyperedges |
        IsHypergraphAllocation hyperedges allocation}
      (fun allocation => hypergraphAllocationRowLoss hyperedges
        hyperedgeWeight vertexWeight allocation i) := by
  refine ⟨hypergraphAllocationDomain_convex hyperedges, ?_⟩
  intro left hleft right hright x y hx hy hxy
  change hypergraphAllocationRowLoss hyperedges hyperedgeWeight vertexWeight
      (x • left + y • right) i ≤
    x * hypergraphAllocationRowLoss hyperedges hyperedgeWeight
        vertexWeight left i +
      y * hypergraphAllocationRowLoss hyperedges hyperedgeWeight
        vertexWeight right i
  rw [hypergraphAllocationRowLoss_affine hyperedges hyperedgeWeight
    vertexWeight x y left right i]

/-- O máximo das perdas por linha é contínuo. -/
theorem hypergraphAllocationWorstLoss_continuous {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight : ι → ℝ) :
    Continuous (fun allocation : HypergraphAllocation hyperedges =>
      POM.worstLoss
        (fun candidate i => hypergraphAllocationRowLoss hyperedges
          hyperedgeWeight vertexWeight candidate i)
        Finset.univ Finset.univ_nonempty allocation) := by
  unfold POM.worstLoss
  apply Continuous.finset_sup'_apply Finset.univ_nonempty
  intro i hi
  exact hypergraphAllocationRowLoss_continuous
    hyperedges hyperedgeWeight vertexWeight i

/-- O problema minimax na forma normal simplex atinge um valor primal. -/
theorem hypergraphAllocationMinimax_exists {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight : ι → ℝ)
    (hnonempty : ∀ edge ∈ hyperedges, edge.Nonempty) :
    ∃ value : ℝ,
      (∀ allocation,
        IsHypergraphAllocation hyperedges allocation →
        ∃ i, value ≤ hypergraphAllocationRowLoss hyperedges
          hyperedgeWeight vertexWeight allocation i) ∧
      ∃ allocation,
        IsHypergraphAllocation hyperedges allocation ∧
        ∀ i, hypergraphAllocationRowLoss hyperedges
          hyperedgeWeight vertexWeight allocation i ≤ value := by
  classical
  let domain : Set (HypergraphAllocation hyperedges) :=
    {allocation | IsHypergraphAllocation hyperedges allocation}
  let objective : HypergraphAllocation hyperedges → ℝ := fun allocation =>
    POM.worstLoss
      (fun candidate i => hypergraphAllocationRowLoss hyperedges
        hyperedgeWeight vertexWeight candidate i)
      Finset.univ Finset.univ_nonempty allocation
  have hcompact : IsCompact domain :=
    hypergraphAllocationDomain_compact hyperedges
  have hdomain : domain.Nonempty :=
    hypergraphAllocationDomain_nonempty hyperedges hnonempty
  have hcontinuous : Continuous objective :=
    hypergraphAllocationWorstLoss_continuous
      hyperedges hyperedgeWeight vertexWeight
  obtain ⟨optimal, hoptimalDomain, hoptimal⟩ :=
    hcompact.exists_isMinOn hdomain hcontinuous.continuousOn
  let value := objective optimal
  refine ⟨value, ?_, optimal, hoptimalDomain, ?_⟩
  · intro allocation hallocation
    have hminimum : value ≤ objective allocation :=
      hoptimal hallocation
    obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
      (fun j => hypergraphAllocationRowLoss hyperedges
        hyperedgeWeight vertexWeight allocation j)
    refine ⟨i, ?_⟩
    unfold objective POM.worstLoss at hminimum
    rw [hsup] at hminimum
    exact hminimum
  · intro i
    have hi := Finset.le_sup'
      (fun j => hypergraphAllocationRowLoss hyperedges
        hyperedgeWeight vertexWeight optimal j)
      (Finset.mem_univ i)
    exact hi

/-- Reordenação exata da perda de Bayes: cada hiperaresta contribui com a
média das alturas segundo sua alocação simplex. -/
theorem hypergraphAllocationBayesLoss_edgeSum {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight prior : ι → ℝ)
    (allocation : HypergraphAllocation hyperedges)
    (hallocation : IsHypergraphAllocation hyperedges allocation) :
    hypergraphAllocationBayesLoss hyperedges hyperedgeWeight
        vertexWeight prior allocation =
      ∑ edge : hyperedges,
        hyperedgeWeight edge.val *
          ∑ i ∈ edge.val,
            allocation edge i * (prior i / vertexWeight i) := by
  classical
  unfold hypergraphAllocationBayesLoss hypergraphAllocationRowLoss
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro edge hedge
  have hrestrict :
      (∑ i,
        prior i *
          ((hyperedgeWeight edge.val / vertexWeight i) *
            allocation edge i)) =
        ∑ i ∈ edge.val,
          prior i *
            ((hyperedgeWeight edge.val / vertexWeight i) *
              allocation edge i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ edge.val)
    intro i hi hiOutside
    rw [hallocation.2.1 edge i hiOutside]
    ring
  rw [hrestrict]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Toda alocação admissível paga pelo menos o funcional hipergáfico para o
prior fixado. -/
theorem hypergraphAllocationBayesLoss_lower {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight prior : ι → ℝ)
    (allocation : HypergraphAllocation hyperedges)
    (hallocation : IsHypergraphAllocation hyperedges allocation)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hnonempty : ∀ edge ∈ hyperedges, edge.Nonempty) :
    hypergraphFunctional hyperedges hyperedgeWeight
        (fun i => prior i / vertexWeight i) ≤
      hypergraphAllocationBayesLoss hyperedges hyperedgeWeight
        vertexWeight prior allocation := by
  classical
  rw [hypergraphAllocationBayesLoss_edgeSum hyperedges
    hyperedgeWeight vertexWeight prior allocation hallocation]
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
  have hedgeNonempty : edge.val.Nonempty :=
    hnonempty edge.val edge.property
  apply mul_le_mul_of_nonneg_left _ (hhyperedgeWeight edge.val)
  unfold hyperedgeMinimum
  simp only [hedgeNonempty, dite_true]
  calc
    edge.val.inf' hedgeNonempty (fun i => prior i / vertexWeight i) =
        ∑ i ∈ edge.val,
          allocation edge i *
            edge.val.inf' hedgeNonempty
              (fun j => prior j / vertexWeight j) := by
      rw [← Finset.sum_mul, hallocation.2.2 edge, one_mul]
    _ ≤ ∑ i ∈ edge.val,
        allocation edge i * (prior i / vertexWeight i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun j => prior j / vertexWeight j) hi)
        (hallocation.1 edge i)

/-- Para todo prior existe uma alocação simplex que atinge o funcional
hipergáfico, concentrando cada hiperaresta num vértice de altura mínima. -/
theorem hypergraphAllocationBayesLoss_attained {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight prior : ι → ℝ)
    (hnonempty : ∀ edge ∈ hyperedges, edge.Nonempty) :
    ∃ allocation : HypergraphAllocation hyperedges,
      IsHypergraphAllocation hyperedges allocation ∧
      hypergraphAllocationBayesLoss hyperedges hyperedgeWeight
          vertexWeight prior allocation =
        hypergraphFunctional hyperedges hyperedgeWeight
          (fun i => prior i / vertexWeight i) := by
  classical
  have hchoice : ∀ edge : hyperedges,
      ∃ i, i ∈ edge.val ∧
        (fun j => prior j / vertexWeight j) i =
          edge.val.inf' (hnonempty edge.val edge.property)
            (fun j => prior j / vertexWeight j) := by
    intro edge
    obtain ⟨i, hi, hminimum⟩ := Finset.exists_mem_eq_inf'
      (hnonempty edge.val edge.property)
      (fun j => prior j / vertexWeight j)
    exact ⟨i, hi, hminimum.symm⟩
  choose chosen hchosenMem hchosenValue using hchoice
  let allocation : HypergraphAllocation hyperedges := fun edge i =>
    if i = chosen edge then 1 else 0
  have hallocation : IsHypergraphAllocation hyperedges allocation := by
    refine ⟨?_, ?_, ?_⟩
    · intro edge i
      by_cases hi : i = chosen edge <;> simp [allocation, hi]
    · intro edge i hiOutside
      have hne : i ≠ chosen edge := by
        intro heq
        subst i
        exact hiOutside (hchosenMem edge)
      simp [allocation, hne]
    · intro edge
      rw [Finset.sum_eq_single (chosen edge)]
      · simp [allocation]
      · intro i hi hne
        simp [allocation, hne]
      · exact fun hnot => (hnot (hchosenMem edge)).elim
  refine ⟨allocation, hallocation, ?_⟩
  rw [hypergraphAllocationBayesLoss_edgeSum hyperedges
    hyperedgeWeight vertexWeight prior allocation hallocation]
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
  unfold hyperedgeMinimum
  simp only [hnonempty edge.val edge.property, dite_true]
  congr 1
  rw [Finset.sum_eq_single (chosen edge)]
  · simp [allocation, hchosenValue edge]
  · intro i hi hne
    simp [allocation, hne]
  · exact fun hnot => (hnot (hchosenMem edge)).elim

/-- Identidade exata do problema de Bayes na forma normal simplex. -/
theorem hypergraphAllocationBayesLoss_minimum_exact {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight prior : ι → ℝ)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hnonempty : ∀ edge ∈ hyperedges, edge.Nonempty) :
    (∀ allocation : HypergraphAllocation hyperedges,
      IsHypergraphAllocation hyperedges allocation →
      hypergraphFunctional hyperedges hyperedgeWeight
          (fun i => prior i / vertexWeight i) ≤
        hypergraphAllocationBayesLoss hyperedges hyperedgeWeight
          vertexWeight prior allocation) ∧
    ∃ allocation : HypergraphAllocation hyperedges,
      IsHypergraphAllocation hyperedges allocation ∧
      hypergraphAllocationBayesLoss hyperedges hyperedgeWeight
          vertexWeight prior allocation =
        hypergraphFunctional hyperedges hyperedgeWeight
          (fun i => prior i / vertexWeight i) := by
  constructor
  · intro allocation hallocation
    exact hypergraphAllocationBayesLoss_lower hyperedges hyperedgeWeight
      vertexWeight prior allocation hallocation hhyperedgeWeight hnonempty
  · exact hypergraphAllocationBayesLoss_attained hyperedges
      hyperedgeWeight vertexWeight prior hnonempty

/-- O valor minimax da forma normal simplex é exatamente a maior densidade
induzida ponderada do hipergrafo. -/
theorem hypergraphAllocationMinimax_exact {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight : ι → ℝ)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i)
    (hnonempty : ∀ edge ∈ hyperedges, edge.Nonempty) :
    (∀ allocation : HypergraphAllocation hyperedges,
      IsHypergraphAllocation hyperedges allocation →
      ∃ i, maximumWeightedHypergraphDensity hyperedges hyperedgeWeight
          vertexWeight ≤
        hypergraphAllocationRowLoss hyperedges hyperedgeWeight
          vertexWeight allocation i) ∧
    ∃ allocation : HypergraphAllocation hyperedges,
      IsHypergraphAllocation hyperedges allocation ∧
      ∀ i, hypergraphAllocationRowLoss hyperedges hyperedgeWeight
          vertexWeight allocation i ≤
        maximumWeightedHypergraphDensity hyperedges hyperedgeWeight
          vertexWeight := by
  classical
  obtain ⟨value, hlower, optimal, hoptimalAllocation, hoptimalUpper⟩ :=
    hypergraphAllocationMinimax_exists hyperedges hyperedgeWeight
      vertexWeight hnonempty
  let domain : Set (HypergraphAllocation hyperedges) :=
    {allocation | IsHypergraphAllocation hyperedges allocation}
  let loss : ι → HypergraphAllocation hyperedges → ℝ := fun i allocation =>
    hypergraphAllocationRowLoss hyperedges hyperedgeWeight
      vertexWeight allocation i
  obtain ⟨prior, hprior, hvalueBayesLower, certificateAction,
      hcertificateDomain, hcertificateRows, hcertificateBayes⟩ :=
    POM.finiteConvexMinimax_certificate domain loss value
      (hypergraphAllocationDomain_convex hyperedges)
      (fun i => hypergraphAllocationRowLoss_convexOn
        hyperedges hyperedgeWeight vertexWeight i)
      hlower ⟨optimal, hoptimalAllocation, hoptimalUpper⟩
  obtain ⟨priorAction, hpriorAction, hpriorActionValue⟩ :=
    hypergraphAllocationBayesLoss_attained hyperedges hyperedgeWeight
      vertexWeight prior hnonempty
  have hvalueLeFunctional :
      value ≤ hypergraphFunctional hyperedges hyperedgeWeight
        (priorHeight vertexWeight prior) := by
    have h := hvalueBayesLower priorAction hpriorAction
    change value ≤ hypergraphAllocationBayesLoss hyperedges
      hyperedgeWeight vertexWeight prior priorAction at h
    simpa [priorHeight, hpriorActionValue] using h
  have hfunctionalLeDensity :
      hypergraphFunctional hyperedges hyperedgeWeight
          (priorHeight vertexWeight prior) ≤
        maximumWeightedHypergraphDensity hyperedges hyperedgeWeight
          vertexWeight :=
    (maximumWeightedHypergraphDensity_dual_exact hyperedges
      hyperedgeWeight vertexWeight hvertexWeight hnonempty).1 prior hprior
  have hvalueLeDensity : value ≤
      maximumWeightedHypergraphDensity hyperedges hyperedgeWeight
        vertexWeight := hvalueLeFunctional.trans hfunctionalLeDensity
  obtain ⟨densityPrior, hdensityPrior, hdensityPriorValue⟩ :=
    (maximumWeightedHypergraphDensity_dual_exact hyperedges
      hyperedgeWeight vertexWeight hvertexWeight hnonempty).2
  have hdensityLeBayes :
      maximumWeightedHypergraphDensity hyperedges hyperedgeWeight
          vertexWeight ≤
        hypergraphAllocationBayesLoss hyperedges hyperedgeWeight
          vertexWeight densityPrior optimal := by
    rw [← hdensityPriorValue]
    exact hypergraphAllocationBayesLoss_lower hyperedges hyperedgeWeight
      vertexWeight densityPrior optimal hoptimalAllocation
      hhyperedgeWeight hnonempty
  have hbayesLeValue :
      hypergraphAllocationBayesLoss hyperedges hyperedgeWeight
          vertexWeight densityPrior optimal ≤ value := by
    unfold hypergraphAllocationBayesLoss
    calc
      (∑ i, densityPrior i *
          hypergraphAllocationRowLoss hyperedges hyperedgeWeight
            vertexWeight optimal i) ≤
          ∑ i, densityPrior i * value := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (hoptimalUpper i) (hdensityPrior.1 i)
      _ = value := by
        rw [← Finset.sum_mul, hdensityPrior.2, one_mul]
  have hdensityLeValue :
      maximumWeightedHypergraphDensity hyperedges hyperedgeWeight
        vertexWeight ≤ value := hdensityLeBayes.trans hbayesLeValue
  have hvalue : value =
      maximumWeightedHypergraphDensity hyperedges hyperedgeWeight
        vertexWeight := le_antisymm hvalueLeDensity hdensityLeValue
  constructor
  · intro allocation hallocation
    obtain ⟨i, hi⟩ := hlower allocation hallocation
    exact ⟨i, by simpa [hvalue] using hi⟩
  · refine ⟨optimal, hoptimalAllocation, ?_⟩
    intro i
    simpa [hvalue] using hoptimalUpper i

/-- Perda por histórico do kernel vetorial polinomial. -/
noncomputable def lagrangeVectorRowLoss {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ)
    (r : ℕ) (action : VectorHyperOutput hyperedges → ℝ[X])
    (i : ι) : ℝ :=
  ∑ output,
    lagrangeHypergraphKernel hyperedges hyperedgeWeight vertexWeight node
      i output *
    lagrangeKernelNormalizer hyperedges hyperedgeWeight vertexWeight node *
    |lagrangeResidual r node (action output) i|

/-- A perda de Bayes vetorial é a média das perdas por histórico. -/
theorem lagrangeVectorBayesLoss_eq_rowSum {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node prior : ι → ℝ)
    (r : ℕ) (action : VectorHyperOutput hyperedges → ℝ[X]) :
    lagrangeVectorBayesLoss hyperedges hyperedgeWeight vertexWeight
        node prior r action =
      ∑ i, prior i * lagrangeVectorRowLoss hyperedges hyperedgeWeight
        vertexWeight node r action i := by
  classical
  unfold lagrangeVectorBayesLoss lagrangeVectorColumnLoss
    lagrangeVectorRowLoss
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro output houtput
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Prior pontual usado para extrair uma única perda por linha. -/
def pointPrior {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℝ :=
  fun j => if j = i then 1 else 0

/-- Um prior pontual extrai exatamente a perda vetorial da linha escolhida. -/
theorem lagrangeVectorBayesLoss_pointPrior {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ)
    (r : ℕ) (action : VectorHyperOutput hyperedges → ℝ[X]) (i : ι) :
    lagrangeVectorBayesLoss hyperedges hyperedgeWeight vertexWeight
        node (pointPrior i) r action =
      lagrangeVectorRowLoss hyperedges hyperedgeWeight vertexWeight
        node r action i := by
  rw [lagrangeVectorBayesLoss_eq_rowSum]
  rw [Finset.sum_eq_single i]
  · simp [pointPrior]
  · intro j hj hji
    simp [pointPrior, hji]
  · simp

/-- Um prior pontual também extrai uma única perda da forma simplex. -/
theorem hypergraphAllocationBayesLoss_pointPrior {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight : ι → ℝ)
    (allocation : HypergraphAllocation hyperedges) (i : ι) :
    hypergraphAllocationBayesLoss hyperedges hyperedgeWeight
        vertexWeight (pointPrior i) allocation =
      hypergraphAllocationRowLoss hyperedges hyperedgeWeight
        vertexWeight allocation i := by
  unfold hypergraphAllocationBayesLoss
  rw [Finset.sum_eq_single i]
  · simp [pointPrior]
  · intro j hj hji
    simp [pointPrior, hji]
  · simp

/-- Ação polinomial obtida de uma alocação simplex: interpola os resíduos
prescritos nas colunas compartilhadas e usa ações exatas nas privadas. -/
noncomputable def lagrangePolynomialActionOfAllocation {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) (node : ι → ℝ) (r : ℕ)
    (allocation : HypergraphAllocation hyperedges) :
    VectorHyperOutput hyperedges → ℝ[X]
  | Sum.inl edge =>
      lagrangeAllocationPolynomial edge.val r node (allocation edge)
  | Sum.inr privateVertex => Polynomial.C (node privateVertex ^ r)

/-- A ação construída de uma alocação simplex é admissível. -/
theorem lagrangePolynomialActionOfAllocation_admissible {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) (node : ι → ℝ) (r : ℕ)
    (hr : 1 ≤ r)
    (huniform : ∀ edge ∈ hyperedges, edge.card = r + 1)
    (hinjective : ∀ edge ∈ hyperedges, Set.InjOn node edge)
    (allocation : HypergraphAllocation hyperedges)
    (hallocation : IsHypergraphAllocation hyperedges allocation) :
    IsAdmissiblePolynomialAction r
      (lagrangePolynomialActionOfAllocation hyperedges node r allocation) := by
  intro output
  cases output with
  | inl edge =>
      exact (lagrangeAllocationPolynomial_spec edge.val r node
        (allocation edge) (huniform edge.val edge.property)
        (hinjective edge.val edge.property) (hallocation.2.2 edge)).1
  | inr privateVertex =>
      change (Polynomial.C (node privateVertex ^ r)).degree <
        (r : WithBot ℕ)
      calc
        (Polynomial.C (node privateVertex ^ r)).degree ≤
            (0 : WithBot ℕ) := Polynomial.degree_C_le
        _ < (r : WithBot ℕ) :=
          WithBot.coe_lt_coe.mpr (Nat.zero_lt_of_lt hr)

/-- O transporte simplex--polinômio preserva exatamente a perda de Bayes para
todo prior, e portanto preserva simultaneamente todas as perdas por linha. -/
theorem lagrangePolynomialActionOfAllocation_bayes_exact {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node prior : ι → ℝ)
    (r : ℕ) (hr : 1 ≤ r)
    (huniform : ∀ edge ∈ hyperedges, edge.card = r + 1)
    (hinjective : ∀ edge ∈ hyperedges, Set.InjOn node edge)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i)
    (allocation : HypergraphAllocation hyperedges)
    (hallocation : IsHypergraphAllocation hyperedges allocation) :
    lagrangeVectorBayesLoss hyperedges hyperedgeWeight vertexWeight node
        prior r
        (lagrangePolynomialActionOfAllocation hyperedges node r allocation) =
      hypergraphAllocationBayesLoss hyperedges hyperedgeWeight
        vertexWeight prior allocation := by
  classical
  rw [hypergraphAllocationBayesLoss_edgeSum hyperedges hyperedgeWeight
    vertexWeight prior allocation hallocation]
  unfold lagrangeVectorBayesLoss
  rw [Fintype.sum_sum_type]
  have hshared :
      (∑ edge : hyperedges,
        lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
          node prior r (Sum.inl edge)
          (lagrangePolynomialActionOfAllocation hyperedges node r
            allocation (Sum.inl edge))) =
        ∑ edge : hyperedges,
          hyperedgeWeight edge.val *
            ∑ i ∈ edge.val,
              allocation edge i * (prior i / vertexWeight i) := by
    apply Finset.sum_congr rfl
    intro edge hedge
    rw [lagrangeVector_sharedColumn_identity hyperedges hyperedgeWeight
      vertexWeight node prior r edge
      (lagrangePolynomialActionOfAllocation hyperedges node r
        allocation (Sum.inl edge)) hhyperedgeWeight hvertexWeight]
    congr 1
    unfold lagrangeLocalObjective
    apply Finset.sum_congr rfl
    intro i hi
    have hresidual :=
      (lagrangeAllocationPolynomial_spec edge.val r node
        (allocation edge) (huniform edge.val edge.property)
        (hinjective edge.val edge.property) (hallocation.2.2 edge)).2 i hi
    change Lagrange.nodalWeight edge.val node i *
      lagrangeResidual r node
        (lagrangeAllocationPolynomial edge.val r node (allocation edge)) i =
      -allocation edge i at hresidual
    simp only [lagrangePolynomialActionOfAllocation]
    rw [hresidual, abs_neg, abs_of_nonneg (hallocation.1 edge i)]
    ring
  rw [hshared]
  have hprivate :
      (∑ privateVertex,
        lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
          node prior r (Sum.inr privateVertex)
          (lagrangePolynomialActionOfAllocation hyperedges node r
            allocation (Sum.inr privateVertex))) = 0 := by
    apply Finset.sum_eq_zero
    intro privateVertex hprivateVertex
    change lagrangeVectorColumnLoss hyperedges hyperedgeWeight vertexWeight
      node prior r (Sum.inr privateVertex)
        (Polynomial.C (node privateVertex ^ r)) = 0
    exact (lagrangeVector_privateColumn_attained_zero hyperedges
      hyperedgeWeight vertexWeight node prior r
      hr privateVertex).2
  rw [hprivate, add_zero]

/-- O transporte simplex--polinômio preserva exatamente cada perda por
histórico. -/
theorem lagrangePolynomialActionOfAllocation_row_exact {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ)
    (r : ℕ) (hr : 1 ≤ r)
    (huniform : ∀ edge ∈ hyperedges, edge.card = r + 1)
    (hinjective : ∀ edge ∈ hyperedges, Set.InjOn node edge)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i)
    (allocation : HypergraphAllocation hyperedges)
    (hallocation : IsHypergraphAllocation hyperedges allocation)
    (i : ι) :
    lagrangeVectorRowLoss hyperedges hyperedgeWeight vertexWeight node r
        (lagrangePolynomialActionOfAllocation hyperedges node r allocation) i =
      hypergraphAllocationRowLoss hyperedges hyperedgeWeight
        vertexWeight allocation i := by
  have h := lagrangePolynomialActionOfAllocation_bayes_exact hyperedges
    hyperedgeWeight vertexWeight node (pointPrior i) r hr huniform hinjective
    hhyperedgeWeight hvertexWeight allocation hallocation
  rw [lagrangeVectorBayesLoss_pointPrior,
    hypergraphAllocationBayesLoss_pointPrior] at h
  exact h

/-- Hiperarestas inteiramente contidas numa subfamília. -/
def internalHyperedges {ι : Type*} [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) (vertices : Finset ι) :
    Finset (Finset ι) :=
  hyperedges.filter fun edge => edge ⊆ vertices

/-- Ação para uma subfamília: nas hiperarestas internas usa a alocação
simplex; nas demais interpola exatamente todos os históricos ativos. -/
noncomputable def lagrangeSubfamilyActionOfAllocation {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) (vertices : Finset ι)
    (node : ι → ℝ) (r : ℕ)
    (allocation : HypergraphAllocation
      (internalHyperedges hyperedges vertices)) :
    VectorHyperOutput hyperedges → ℝ[X]
  | Sum.inl edge =>
      if h : edge.val ⊆ vertices then
        lagrangeAllocationPolynomial edge.val r node
          (allocation ⟨edge.val, Finset.mem_filter.mpr
            ⟨edge.property, h⟩⟩)
      else
        Lagrange.interpolate (edge.val ∩ vertices) node
          (fun i => node i ^ r)
  | Sum.inr privateVertex => Polynomial.C (node privateVertex ^ r)

/-- A ação construída para uma subfamília é admissível. -/
theorem lagrangeSubfamilyActionOfAllocation_admissible {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) (vertices : Finset ι)
    (node : ι → ℝ) (r : ℕ) (hr : 1 ≤ r)
    (huniform : ∀ edge ∈ hyperedges, edge.card = r + 1)
    (hinjective : ∀ edge ∈ hyperedges, Set.InjOn node edge)
    (allocation : HypergraphAllocation
      (internalHyperedges hyperedges vertices))
    (hallocation : IsHypergraphAllocation
      (internalHyperedges hyperedges vertices) allocation) :
    IsAdmissiblePolynomialAction r
      (lagrangeSubfamilyActionOfAllocation hyperedges vertices node r
        allocation) := by
  classical
  intro output
  cases output with
  | inl edge =>
      by_cases hinternal : edge.val ⊆ vertices
      · simp only [lagrangeSubfamilyActionOfAllocation, dif_pos hinternal]
        let filteredEdge : internalHyperedges hyperedges vertices :=
          ⟨edge.val, Finset.mem_filter.mpr ⟨edge.property, hinternal⟩⟩
        exact (lagrangeAllocationPolynomial_spec edge.val r node
          (allocation filteredEdge) (huniform edge.val edge.property)
          (hinjective edge.val edge.property)
          (hallocation.2.2 filteredEdge)).1
      · simp only [lagrangeSubfamilyActionOfAllocation, dif_neg hinternal]
        have hinterSubset : edge.val ∩ vertices ⊆ edge.val :=
          Finset.inter_subset_left
        have hinterNe : edge.val ∩ vertices ≠ edge.val := by
          intro heq
          apply hinternal
          intro i hi
          have hinter : i ∈ edge.val ∩ vertices := by simpa [heq] using hi
          exact (Finset.mem_inter.mp hinter).2
        have hinterStrict : edge.val ∩ vertices ⊂ edge.val :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hinterSubset, hinterNe⟩
        have hcardInter : (edge.val ∩ vertices).card ≤ r := by
          have hlt := Finset.card_lt_card hinterStrict
          rw [huniform edge.val edge.property] at hlt
          omega
        have hinjectiveInter :
            Set.InjOn node (↑(edge.val ∩ vertices) : Set ι) :=
          (hinjective edge.val edge.property).mono
            (by
              intro i hi
              exact (Finset.mem_inter.mp hi).1)
        calc
          (Lagrange.interpolate (edge.val ∩ vertices) node
              (fun i => node i ^ r)).degree <
              ((edge.val ∩ vertices).card : WithBot ℕ) :=
            Lagrange.degree_interpolate_lt
              (r := fun i => node i ^ r) hinjectiveInter
          _ ≤ (r : WithBot ℕ) := WithBot.coe_le_coe.mpr hcardInter
  | inr privateVertex =>
      change (Polynomial.C (node privateVertex ^ r)).degree <
        (r : WithBot ℕ)
      calc
        (Polynomial.C (node privateVertex ^ r)).degree ≤
            (0 : WithBot ℕ) := Polynomial.degree_C_le
        _ < (r : WithBot ℕ) :=
          WithBot.coe_lt_coe.mpr (Nat.zero_lt_of_lt hr)

/-- Numa hiperaresta externa, a ação da subfamília interpola exatamente todo
histórico ativo incidente. -/
theorem lagrangeSubfamilyAction_external_residual_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) (vertices : Finset ι)
    (node : ι → ℝ) (r : ℕ)
    (hinjective : ∀ edge ∈ hyperedges, Set.InjOn node edge)
    (allocation : HypergraphAllocation
      (internalHyperedges hyperedges vertices))
    (edge : hyperedges) (i : ι)
    (hiEdge : i ∈ edge.val) (hiVertices : i ∈ vertices)
    (hexternal : ¬ edge.val ⊆ vertices) :
    lagrangeResidual r node
      (lagrangeSubfamilyActionOfAllocation hyperedges vertices node r
        allocation (Sum.inl edge)) i = 0 := by
  classical
  simp only [lagrangeSubfamilyActionOfAllocation, dif_neg hexternal]
  have hinterSubset : edge.val ∩ vertices ⊆ edge.val :=
    Finset.inter_subset_left
  have hinjectiveInter :
      Set.InjOn node (↑(edge.val ∩ vertices) : Set ι) :=
    (hinjective edge.val edge.property).mono
      (by
        intro j hj
        exact (Finset.mem_inter.mp hj).1)
  have hiInter : i ∈ edge.val ∩ vertices :=
    Finset.mem_inter.mpr ⟨hiEdge, hiVertices⟩
  have heval := Lagrange.eval_interpolate_at_node
    (r := fun j => node j ^ r) hinjectiveInter hiInter
  unfold lagrangeResidual
  rw [heval]
  ring

/-- Contribuição exata de uma coluna compartilhada à perda de uma linha. -/
theorem lagrangeVector_sharedRowTerm_identity {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i)
    (r : ℕ) (edge : hyperedges) (polynomial : ℝ[X]) (i : ι) :
    lagrangeHypergraphKernel hyperedges hyperedgeWeight vertexWeight node
        i (Sum.inl edge) *
        lagrangeKernelNormalizer hyperedges hyperedgeWeight vertexWeight node *
        |lagrangeResidual r node polynomial i| =
      if i ∈ edge.val then
        (hyperedgeWeight edge.val / vertexWeight i) *
          |Lagrange.nodalWeight edge.val node i *
            lagrangeResidual r node polynomial i|
      else 0 := by
  classical
  have hnormalizer : lagrangeKernelNormalizer hyperedges hyperedgeWeight
      vertexWeight node ≠ 0 := ne_of_gt
    (lagrangeKernelNormalizer_pos hyperedges hyperedgeWeight
      vertexWeight node hhyperedgeWeight hvertexWeight)
  unfold lagrangeHypergraphKernel
  change
    (lagrangeHyperedgeBaseMass hyperedgeWeight vertexWeight node edge.val i /
        lagrangeKernelNormalizer hyperedges hyperedgeWeight vertexWeight node) *
      lagrangeKernelNormalizer hyperedges hyperedgeWeight vertexWeight node *
      |lagrangeResidual r node polynomial i| = _
  rw [div_mul_cancel₀ _ hnormalizer]
  unfold lagrangeHyperedgeBaseMass
  by_cases hi : i ∈ edge.val
  · rw [if_pos hi, if_pos hi, abs_mul]
    field_simp [ne_of_gt (hvertexWeight i)]
    ring
  · rw [if_neg hi, if_neg hi]
    ring

/-- A ação constante da saída privada não produz perda em nenhuma linha. -/
theorem lagrangeVector_privateRowTerm_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ)
    (r : ℕ) (privateVertex i : ι) :
    lagrangeHypergraphKernel hyperedges hyperedgeWeight vertexWeight node
        i (Sum.inr privateVertex) *
        lagrangeKernelNormalizer hyperedges hyperedgeWeight vertexWeight node *
        |lagrangeResidual r node
          (Polynomial.C (node privateVertex ^ r)) i| = 0 := by
  by_cases hi : i = privateVertex
  · subst i
    simp [lagrangeResidual]
  · simp [lagrangeHypergraphKernel, hi]

/-- Filtrar as hiperarestas internas e depois induzir em `subset` equivale a
induzir o hipergrafo original na interseção com a subfamília. -/
theorem inducedHyperedgeWeight_internal_eq_inter {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertices subset : Finset ι) :
    inducedHyperedgeWeight (internalHyperedges hyperedges vertices)
        hyperedgeWeight subset =
      inducedHyperedgeWeight hyperedges hyperedgeWeight
        (subset ∩ vertices) := by
  classical
  unfold inducedHyperedgeWeight internalHyperedges
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro edge hedge
  by_cases hvertices : edge ⊆ vertices
  · by_cases hsubset : edge ⊆ subset
    · have hinter : edge ⊆ subset ∩ vertices := by
        intro i hi
        exact Finset.mem_inter.mpr ⟨hsubset hi, hvertices hi⟩
      simp [hvertices, hsubset, hinter]
    · have hinter : ¬edge ⊆ subset ∩ vertices := by
        intro h
        exact hsubset fun i hi => (Finset.mem_inter.mp (h hi)).1
      simp [hvertices, hsubset, hinter]
  · have hinter : ¬edge ⊆ subset ∩ vertices := by
      intro h
      exact hvertices fun i hi => (Finset.mem_inter.mp (h hi)).2
    simp [hvertices, hinter]

/-- A massa ponderada da interseção é no máximo a massa do conjunto. -/
theorem weightedVertexMass_inter_le {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (vertexWeight : ι → ℝ) (hvertexWeight : ∀ i, 0 < vertexWeight i)
    (subset vertices : Finset ι) :
    weightedVertexMass vertexWeight (subset ∩ vertices) ≤
      weightedVertexMass vertexWeight subset := by
  unfold weightedVertexMass
  exact Finset.sum_le_sum_of_subset_of_nonneg
    Finset.inter_subset_left
    (fun i hiOutside hiInter => (hvertexWeight i).le)

/-- Toda massa induzida do hipergrafo filtrado é controlada pela densidade
máxima localizada da subfamília. -/
theorem inducedInternalHyperedgeWeight_le_maximumOn_mul_mass {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (vertices subset : Finset ι)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i)
    (hnonempty : ∀ edge ∈ hyperedges, edge.Nonempty) :
    inducedHyperedgeWeight (internalHyperedges hyperedges vertices)
        hyperedgeWeight subset ≤
      maximumWeightedHypergraphDensityOn hyperedges hyperedgeWeight
          vertexWeight vertices *
        weightedVertexMass vertexWeight subset := by
  classical
  rw [inducedHyperedgeWeight_internal_eq_inter hyperedges
    hyperedgeWeight vertices subset]
  have hmaximumNonneg := maximumWeightedHypergraphDensityOn_nonneg
    hyperedges hyperedgeWeight vertexWeight vertices
    hhyperedgeWeight hvertexWeight
  by_cases hinter : (subset ∩ vertices).Nonempty
  · have hmass := weightedVertexMass_pos vertexWeight
      (subset ∩ vertices) hvertexWeight hinter
    have hdensity := weightedInducedHypergraphDensity_le_maximumOn
      hyperedges hyperedgeWeight vertexWeight vertices
      (subset ∩ vertices) Finset.inter_subset_right hinter
    have hinduced : inducedHyperedgeWeight hyperedges hyperedgeWeight
        (subset ∩ vertices) ≤
      maximumWeightedHypergraphDensityOn hyperedges hyperedgeWeight
          vertexWeight vertices *
        weightedVertexMass vertexWeight (subset ∩ vertices) :=
      (div_le_iff₀ hmass).1 hdensity
    exact hinduced.trans
      (mul_le_mul_of_nonneg_left
        (weightedVertexMass_inter_le vertexWeight hvertexWeight
          subset vertices) hmaximumNonneg)
  · have hinterEmpty : subset ∩ vertices = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hinter
    rw [hinterEmpty]
    have hzero : inducedHyperedgeWeight hyperedges hyperedgeWeight ∅ = 0 := by
      unfold inducedHyperedgeWeight
      apply Finset.sum_eq_zero
      intro edge hedge
      have hedgeNonempty := hnonempty edge hedge
      have hnot : ¬edge ⊆ (∅ : Finset ι) := by
        intro hs
        obtain ⟨i, hi⟩ := hedgeNonempty
        simpa using hs hi
      simp [hnot]
    rw [hzero]
    exact mul_nonneg hmaximumNonneg
      (by
        unfold weightedVertexMass
        exact Finset.sum_nonneg fun i hi => (hvertexWeight i).le)

/-- A densidade global do hipergrafo de arestas internas não excede a
densidade máxima localizada no hipergrafo original. -/
theorem maximumInternalHypergraphDensity_le_maximumOn {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (vertices : Finset ι)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i)
    (hnonempty : ∀ edge ∈ hyperedges, edge.Nonempty) :
    maximumWeightedHypergraphDensity
        (internalHyperedges hyperedges vertices) hyperedgeWeight
        vertexWeight ≤
      maximumWeightedHypergraphDensityOn hyperedges hyperedgeWeight
        vertexWeight vertices := by
  classical
  have hinternalNonempty :
      ∀ edge ∈ internalHyperedges hyperedges vertices, edge.Nonempty := by
    intro edge hedge
    exact hnonempty edge (Finset.mem_filter.mp hedge).1
  obtain ⟨prior, hprior, hpriorValue⟩ :=
    (maximumWeightedHypergraphDensity_dual_exact
      (internalHyperedges hyperedges vertices) hyperedgeWeight
      vertexWeight hvertexWeight hinternalNonempty).2
  have hheight : ∀ i, 0 ≤ priorHeight vertexWeight prior i := by
    intro i
    exact div_nonneg (hprior.1 i) (hvertexWeight i).le
  have hbound := hypergraphFunctional_le_density
    (internalHyperedges hyperedges vertices) hyperedgeWeight
    vertexWeight (priorHeight vertexWeight prior)
    (maximumWeightedHypergraphDensityOn hyperedges hyperedgeWeight
      vertexWeight vertices) hheight hinternalNonempty
    (fun subset =>
      inducedInternalHyperedgeWeight_le_maximumOn_mul_mass
        hyperedges hyperedgeWeight vertexWeight vertices subset
        hhyperedgeWeight hvertexWeight hnonempty)
  rw [graphVertexFunctional_priorHeight vertexWeight prior hvertexWeight,
    hprior.2, mul_one, hpriorValue] at hbound
  exact hbound

/-- Para um histórico ativo, a ação da subfamília preserva exatamente a perda
da alocação simplex sobre as hiperarestas internas. -/
theorem lagrangeSubfamilyAction_row_exact {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ)
    (vertices : Finset ι) (r : ℕ)
    (huniform : ∀ edge ∈ hyperedges, edge.card = r + 1)
    (hinjective : ∀ edge ∈ hyperedges, Set.InjOn node edge)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i)
    (allocation : HypergraphAllocation
      (internalHyperedges hyperedges vertices))
    (hallocation : IsHypergraphAllocation
      (internalHyperedges hyperedges vertices) allocation)
    (i : ι) (hiVertices : i ∈ vertices) :
    lagrangeVectorRowLoss hyperedges hyperedgeWeight vertexWeight node r
        (lagrangeSubfamilyActionOfAllocation hyperedges vertices node r
          allocation) i =
      hypergraphAllocationRowLoss (internalHyperedges hyperedges vertices)
        hyperedgeWeight vertexWeight allocation i := by
  classical
  unfold lagrangeVectorRowLoss
  rw [Fintype.sum_sum_type]
  have hprivate :
      (∑ privateVertex,
        lagrangeHypergraphKernel hyperedges hyperedgeWeight vertexWeight node
            i (Sum.inr privateVertex) *
          lagrangeKernelNormalizer hyperedges hyperedgeWeight vertexWeight node *
          |lagrangeResidual r node
            (lagrangeSubfamilyActionOfAllocation hyperedges vertices node r
              allocation (Sum.inr privateVertex)) i|) = 0 := by
    apply Finset.sum_eq_zero
    intro privateVertex hprivateVertex
    change
      lagrangeHypergraphKernel hyperedges hyperedgeWeight vertexWeight node
          i (Sum.inr privateVertex) *
        lagrangeKernelNormalizer hyperedges hyperedgeWeight vertexWeight node *
        |lagrangeResidual r node
          (Polynomial.C (node privateVertex ^ r)) i| = 0
    exact lagrangeVector_privateRowTerm_zero hyperedges hyperedgeWeight
      vertexWeight node r privateVertex i
  rw [hprivate, add_zero]
  unfold hypergraphAllocationRowLoss
  let fullTerm : Finset ι → ℝ := fun edge =>
    if h : edge ∈ hyperedges then
      lagrangeHypergraphKernel hyperedges hyperedgeWeight vertexWeight node
          i (Sum.inl ⟨edge, h⟩) *
        lagrangeKernelNormalizer hyperedges hyperedgeWeight vertexWeight node *
        |lagrangeResidual r node
          (lagrangeSubfamilyActionOfAllocation hyperedges vertices node r
            allocation (Sum.inl ⟨edge, h⟩)) i|
    else 0
  have hfull :
      (∑ edge : hyperedges,
        lagrangeHypergraphKernel hyperedges hyperedgeWeight vertexWeight node
            i (Sum.inl edge) *
          lagrangeKernelNormalizer hyperedges hyperedgeWeight vertexWeight node *
          |lagrangeResidual r node
            (lagrangeSubfamilyActionOfAllocation hyperedges vertices node r
              allocation (Sum.inl edge)) i|) =
        ∑ edge ∈ hyperedges, fullTerm edge := by
    simpa [fullTerm] using
      (Finset.sum_subtype (p := fun edge => edge ∈ hyperedges)
        (F := inferInstance) hyperedges (fun _ => Iff.rfl) fullTerm).symm
  rw [hfull]
  let filteredTerm : Finset ι → ℝ := fun edge =>
    if h : edge ∈ internalHyperedges hyperedges vertices then
      (hyperedgeWeight edge / vertexWeight i) * allocation ⟨edge, h⟩ i
    else 0
  have hfiltered :
      (∑ edge : internalHyperedges hyperedges vertices,
        hyperedgeWeight edge.val / vertexWeight i * allocation edge i) =
        ∑ edge ∈ internalHyperedges hyperedges vertices,
          filteredTerm edge := by
    calc
      (∑ edge : internalHyperedges hyperedges vertices,
        hyperedgeWeight edge.val / vertexWeight i * allocation edge i) =
          ∑ edge : internalHyperedges hyperedges vertices,
            filteredTerm edge.val := by
        apply Finset.sum_congr rfl
        intro edge hedge
        simp [filteredTerm, edge.property]
      _ = ∑ edge ∈ internalHyperedges hyperedges vertices,
          filteredTerm edge := by
        exact (Finset.sum_subtype
          (p := fun edge => edge ∈ internalHyperedges hyperedges vertices)
          (F := inferInstance) (internalHyperedges hyperedges vertices)
          (fun _ => Iff.rfl) filteredTerm).symm
  rw [hfiltered]
  unfold internalHyperedges
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro edge hedge
  simp only [fullTerm, hedge, dite_true]
  by_cases hinternal : edge ⊆ vertices
  · have hedgeFiltered : edge ∈ internalHyperedges hyperedges vertices :=
      Finset.mem_filter.mpr ⟨hedge, hinternal⟩
    let filteredEdge : internalHyperedges hyperedges vertices :=
      ⟨edge, hedgeFiltered⟩
    rw [if_pos hinternal]
    simp only [filteredTerm, internalHyperedges,
      Finset.mem_filter, hedge, hinternal, and_self, dite_true]
    rw [lagrangeVector_sharedRowTerm_identity hyperedges hyperedgeWeight
      vertexWeight node hhyperedgeWeight hvertexWeight r
      ⟨edge, hedge⟩
      (lagrangeSubfamilyActionOfAllocation hyperedges vertices node r
        allocation (Sum.inl ⟨edge, hedge⟩)) i]
    simp only [lagrangeSubfamilyActionOfAllocation, dif_pos hinternal]
    by_cases hiEdge : i ∈ edge
    · rw [if_pos hiEdge]
      have hresidual :=
        (lagrangeAllocationPolynomial_spec edge r node
          (allocation filteredEdge) (huniform edge hedge)
          (hinjective edge hedge) (hallocation.2.2 filteredEdge)).2 i hiEdge
      rw [hresidual, abs_neg,
        abs_of_nonneg (hallocation.1 filteredEdge i)]
    · rw [if_neg hiEdge, hallocation.2.1 filteredEdge i hiEdge]
      ring
  · rw [if_neg hinternal]
    rw [lagrangeVector_sharedRowTerm_identity hyperedges hyperedgeWeight
      vertexWeight node hhyperedgeWeight hvertexWeight r
      ⟨edge, hedge⟩
      (lagrangeSubfamilyActionOfAllocation hyperedges vertices node r
        allocation (Sum.inl ⟨edge, hedge⟩)) i]
    by_cases hiEdge : i ∈ edge
    · rw [if_pos hiEdge]
      have hzero := lagrangeSubfamilyAction_external_residual_zero
        hyperedges vertices node r hinjective allocation ⟨edge, hedge⟩ i
        hiEdge hiVertices hinternal
      rw [hzero]
      simp
    · rw [if_neg hiEdge]

/-- Valor minimax exato de toda subfamília não vazia do mesmo kernel
vetorial. O valor é a maior densidade hipergáfica entre seus subconjuntos. -/
theorem lagrangeVectorSubfamilyMinimax_exact {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ)
    (vertices : Finset ι) (hvertices : vertices.Nonempty)
    (r : ℕ) (hr : 1 ≤ r)
    (huniform : ∀ edge ∈ hyperedges, edge.card = r + 1)
    (hinjective : ∀ edge ∈ hyperedges, Set.InjOn node edge)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i) :
    (∀ action : VectorHyperOutput hyperedges → ℝ[X],
      IsAdmissiblePolynomialAction r action →
      ∃ i ∈ vertices,
        maximumWeightedHypergraphDensityOn hyperedges hyperedgeWeight
            vertexWeight vertices ≤
          lagrangeVectorRowLoss hyperedges hyperedgeWeight vertexWeight
            node r action i) ∧
    ∃ action : VectorHyperOutput hyperedges → ℝ[X],
      IsAdmissiblePolynomialAction r action ∧
      ∀ i ∈ vertices,
        lagrangeVectorRowLoss hyperedges hyperedgeWeight vertexWeight
            node r action i ≤
          maximumWeightedHypergraphDensityOn hyperedges hyperedgeWeight
            vertexWeight vertices := by
  classical
  have hnonempty : ∀ edge ∈ hyperedges, edge.Nonempty := by
    intro edge hedge
    apply Finset.card_pos.mp
    rw [huniform edge hedge]
    omega
  obtain ⟨denseSubset, hdenseNonempty, hdenseSubset, hdenseValue⟩ :=
    exists_maximumWeightedHypergraphDensityOn_set hyperedges
      hyperedgeWeight vertexWeight vertices hvertices
  let densePrior := weightedUniformPrior vertexWeight denseSubset
  have hdensePrior : POM.IsPrior densePrior :=
    weightedUniformPrior_isPrior vertexWeight denseSubset
      hvertexWeight hdenseNonempty
  have hdenseFunctional :
      hypergraphFunctional hyperedges hyperedgeWeight
          (priorHeight vertexWeight densePrior) =
        maximumWeightedHypergraphDensityOn hyperedges hyperedgeWeight
          vertexWeight vertices := by
    rw [hypergraphFunctional_weightedUniformPrior hyperedges
      hyperedgeWeight vertexWeight denseSubset hvertexWeight
      hdenseNonempty hnonempty]
    exact hdenseValue
  constructor
  · intro action haction
    have hbayesLower := lagrangeVectorBayesLoss_lower hyperedges
      hyperedgeWeight vertexWeight node densePrior r hr huniform
      hinjective hhyperedgeWeight hvertexWeight hdensePrior.1
      action haction
    have hlocalizedLower :
        maximumWeightedHypergraphDensityOn hyperedges hyperedgeWeight
            vertexWeight vertices ≤
          ∑ i, densePrior i *
            lagrangeVectorRowLoss hyperedges hyperedgeWeight vertexWeight
              node r action i := by
      rw [← hdenseFunctional]
      simpa [lagrangeVectorBayesLoss_eq_rowSum, priorHeight] using
        hbayesLower
    obtain ⟨maximumIndex, hmaximumIndex, hmaximumValue⟩ :=
      Finset.exists_mem_eq_sup' hvertices
        (fun i => lagrangeVectorRowLoss hyperedges hyperedgeWeight
          vertexWeight node r action i)
    refine ⟨maximumIndex, hmaximumIndex, hlocalizedLower.trans ?_⟩
    calc
      (∑ i, densePrior i *
          lagrangeVectorRowLoss hyperedges hyperedgeWeight vertexWeight
            node r action i) ≤
          ∑ i, densePrior i *
            lagrangeVectorRowLoss hyperedges hyperedgeWeight vertexWeight
              node r action maximumIndex := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hiVertices : i ∈ vertices
        · exact mul_le_mul_of_nonneg_left
            (by
              rw [← hmaximumValue]
              exact Finset.le_sup'
                (fun j => lagrangeVectorRowLoss hyperedges hyperedgeWeight
                  vertexWeight node r action j) hiVertices)
            (hdensePrior.1 i)
        · have hiDense : i ∉ denseSubset := fun hiDense =>
            hiVertices (hdenseSubset hiDense)
          have hzero : densePrior i = 0 := by
            simp [densePrior, weightedUniformPrior, hiDense]
          simp [hzero]
      _ = lagrangeVectorRowLoss hyperedges hyperedgeWeight vertexWeight
          node r action maximumIndex := by
        rw [← Finset.sum_mul, hdensePrior.2, one_mul]
  · have hinternalUniform :
        ∀ edge ∈ internalHyperedges hyperedges vertices,
          edge.card = r + 1 := by
      intro edge hedge
      exact huniform edge (Finset.mem_filter.mp hedge).1
    have hinternalNonempty :
        ∀ edge ∈ internalHyperedges hyperedges vertices,
          edge.Nonempty := by
      intro edge hedge
      exact hnonempty edge (Finset.mem_filter.mp hedge).1
    obtain ⟨allocation, hallocation, hallocationUpper⟩ :=
      (hypergraphAllocationMinimax_exact
        (internalHyperedges hyperedges vertices) hyperedgeWeight
        vertexWeight hhyperedgeWeight hvertexWeight hinternalNonempty).2
    let action := lagrangeSubfamilyActionOfAllocation
      hyperedges vertices node r allocation
    refine ⟨action,
      lagrangeSubfamilyActionOfAllocation_admissible hyperedges vertices
        node r hr huniform hinjective allocation hallocation, ?_⟩
    intro i hiVertices
    rw [show lagrangeVectorRowLoss hyperedges hyperedgeWeight vertexWeight
        node r action i =
      hypergraphAllocationRowLoss
        (internalHyperedges hyperedges vertices) hyperedgeWeight
          vertexWeight allocation i by
      exact lagrangeSubfamilyAction_row_exact hyperedges hyperedgeWeight
        vertexWeight node vertices r huniform hinjective
        hhyperedgeWeight hvertexWeight allocation hallocation i hiVertices]
    exact (hallocationUpper i).trans
      (maximumInternalHypergraphDensity_le_maximumOn hyperedges
        hyperedgeWeight vertexWeight vertices hhyperedgeWeight
        hvertexWeight hnonempty)

/-- Máximo, até a ordem `k`, dos valores localizados das subfamílias. -/
noncomputable def maximumVectorSubfamilyValueUpTo {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  (nonemptyVertexSetsUpTo ι k).sup'
    (by
      classical
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨{i}, by simp [nonemptyVertexSetsUpTo, hk]⟩)
    (maximumWeightedHypergraphDensityOn hyperedges hyperedgeWeight
      vertexWeight)

/-- O perfil obtido maximizando os riscos exatos das subfamílias coincide com
a densidade hipergáfica truncada por cardinalidade. -/
theorem maximumVectorSubfamilyValueUpTo_eq_densityUpTo {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι)) (hyperedgeWeight : Finset ι → ℝ)
    (vertexWeight : ι → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    maximumVectorSubfamilyValueUpTo hyperedges hyperedgeWeight
        vertexWeight k hk =
      maximumWeightedHypergraphDensityUpTo hyperedges hyperedgeWeight
        vertexWeight k hk := by
  classical
  apply le_antisymm
  · unfold maximumVectorSubfamilyValueUpTo
    apply Finset.sup'_le
    intro vertices hverticesFamily
    have hadmissible : vertices.Nonempty ∧ vertices.card ≤ k := by
      simpa [nonemptyVertexSetsUpTo] using hverticesFamily
    obtain ⟨subset, hsubsetNonempty, hsubset, hsubsetValue⟩ :=
      exists_maximumWeightedHypergraphDensityOn_set hyperedges
        hyperedgeWeight vertexWeight vertices hadmissible.1
    rw [← hsubsetValue]
    exact weightedInducedHypergraphDensity_le_maximumUpTo
      hyperedges hyperedgeWeight vertexWeight k hk subset
      hsubsetNonempty
      ((Finset.card_le_card hsubset).trans hadmissible.2)
  · obtain ⟨vertices, hverticesNonempty, hverticesCard,
      hverticesValue⟩ :=
      exists_maximumWeightedHypergraphDensityUpTo_set hyperedges
        hyperedgeWeight vertexWeight k hk
    have hverticesFamily :
        vertices ∈ nonemptyVertexSetsUpTo ι k := by
      simp [nonemptyVertexSetsUpTo, hverticesNonempty, hverticesCard]
    have hlocalLower :
        weightedInducedHypergraphDensity hyperedges hyperedgeWeight
            vertexWeight vertices ≤
          maximumWeightedHypergraphDensityOn hyperedges hyperedgeWeight
            vertexWeight vertices :=
      weightedInducedHypergraphDensity_le_maximumOn hyperedges
        hyperedgeWeight vertexWeight vertices vertices
        (Finset.Subset.rfl) hverticesNonempty
    rw [← hverticesValue]
    exact hlocalLower.trans
      (Finset.le_sup'
        (maximumWeightedHypergraphDensityOn hyperedges hyperedgeWeight
          vertexWeight) hverticesFamily)

/-- Fechamento primal exato da construção vetorial: o risco minimax sobre
ações polinomiais admissíveis coincide com a densidade hipergáfica máxima. -/
theorem lagrangeVectorMinimax_exact {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hyperedges : Finset (Finset ι))
    (hyperedgeWeight : Finset ι → ℝ) (vertexWeight node : ι → ℝ)
    (r : ℕ) (hr : 1 ≤ r)
    (huniform : ∀ edge ∈ hyperedges, edge.card = r + 1)
    (hinjective : ∀ edge ∈ hyperedges, Set.InjOn node edge)
    (hhyperedgeWeight : ∀ edge, 0 ≤ hyperedgeWeight edge)
    (hvertexWeight : ∀ i, 0 < vertexWeight i) :
    (∀ action : VectorHyperOutput hyperedges → ℝ[X],
      IsAdmissiblePolynomialAction r action →
      ∃ i, maximumWeightedHypergraphDensity hyperedges hyperedgeWeight
          vertexWeight ≤
        lagrangeVectorRowLoss hyperedges hyperedgeWeight vertexWeight
          node r action i) ∧
    ∃ action : VectorHyperOutput hyperedges → ℝ[X],
      IsAdmissiblePolynomialAction r action ∧
      ∀ i, lagrangeVectorRowLoss hyperedges hyperedgeWeight vertexWeight
          node r action i ≤
        maximumWeightedHypergraphDensity hyperedges hyperedgeWeight
          vertexWeight := by
  classical
  have hnonempty : ∀ edge ∈ hyperedges, edge.Nonempty := by
    intro edge hedge
    apply Finset.card_pos.mp
    rw [huniform edge hedge]
    omega
  obtain ⟨densityPrior, hdensityPrior, hdensityPriorValue⟩ :=
    (maximumWeightedHypergraphDensity_dual_exact hyperedges
      hyperedgeWeight vertexWeight hvertexWeight hnonempty).2
  constructor
  · intro action haction
    have hbayesLower := lagrangeVectorBayesLoss_lower hyperedges
      hyperedgeWeight vertexWeight node densityPrior r hr huniform
      hinjective hhyperedgeWeight hvertexWeight hdensityPrior.1
      action haction
    have hbayesLower' :
        maximumWeightedHypergraphDensity hyperedges hyperedgeWeight
            vertexWeight ≤
          lagrangeVectorBayesLoss hyperedges hyperedgeWeight vertexWeight
            node densityPrior r action := by
      rw [← hdensityPriorValue]
      simpa [priorHeight] using hbayesLower
    rw [lagrangeVectorBayesLoss_eq_rowSum] at hbayesLower'
    obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
      (fun j => lagrangeVectorRowLoss hyperedges hyperedgeWeight
        vertexWeight node r action j)
    refine ⟨i, hbayesLower'.trans ?_⟩
    calc
      (∑ j, densityPrior j *
          lagrangeVectorRowLoss hyperedges hyperedgeWeight vertexWeight
            node r action j) ≤
          ∑ j, densityPrior j *
            POM.worstLoss
              (fun candidate k => lagrangeVectorRowLoss hyperedges
                hyperedgeWeight vertexWeight node r candidate k)
              Finset.univ Finset.univ_nonempty action := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun k => lagrangeVectorRowLoss hyperedges
            hyperedgeWeight vertexWeight node r action k)
            (Finset.mem_univ j))
          (hdensityPrior.1 j)
      _ = POM.worstLoss
          (fun candidate k => lagrangeVectorRowLoss hyperedges
            hyperedgeWeight vertexWeight node r candidate k)
          Finset.univ Finset.univ_nonempty action := by
        rw [← Finset.sum_mul, hdensityPrior.2, one_mul]
      _ = lagrangeVectorRowLoss hyperedges hyperedgeWeight
          vertexWeight node r action i := hsup
  · obtain ⟨allocation, hallocation, hallocationUpper⟩ :=
      (hypergraphAllocationMinimax_exact hyperedges hyperedgeWeight
        vertexWeight hhyperedgeWeight hvertexWeight hnonempty).2
    let action := lagrangePolynomialActionOfAllocation
      hyperedges node r allocation
    refine ⟨action,
      lagrangePolynomialActionOfAllocation_admissible hyperedges node r
        hr huniform hinjective allocation hallocation, ?_⟩
    intro i
    rw [show lagrangeVectorRowLoss hyperedges hyperedgeWeight vertexWeight
        node r action i =
      hypergraphAllocationRowLoss hyperedges hyperedgeWeight
        vertexWeight allocation i by
      exact lagrangePolynomialActionOfAllocation_row_exact hyperedges
        hyperedgeWeight vertexWeight node r hr huniform hinjective
        hhyperedgeWeight hvertexWeight allocation hallocation i]
    exact hallocationUpper i

end PerfisMinimax
