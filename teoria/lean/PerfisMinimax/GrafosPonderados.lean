import PerfisMinimax.LeisBinomiais

namespace PerfisMinimax

/-!
Grafos ponderados finitos e densidades induzidas de cardinalidade exata.
Uma aresta é representada por um par orientado armazenado uma única vez;
nenhuma hipótese de simetria é necessária para as desigualdades.
-/

/-- Peso total das arestas cujos dois extremos pertencem ao conjunto
induzido `vertices`. -/
noncomputable def inducedEdgeWeight {ι : Type*}
    (edges : Finset (ι × ι)) (weight : ι × ι → ℝ)
    (vertices : Finset ι) : ℝ := by
  classical
  exact ∑ edge ∈ edges,
    if edge.1 ∈ vertices ∧ edge.2 ∈ vertices then weight edge else 0

/-- O peso induzido é monótono sob inclusão quando os pesos das arestas
são não negativos. -/
theorem inducedEdgeWeight_mono {ι : Type*} [DecidableEq ι]
    (edges : Finset (ι × ι)) (weight : ι × ι → ℝ)
    (small large : Finset ι)
    (hweight : ∀ edge ∈ edges, 0 ≤ weight edge)
    (hsubset : small ⊆ large) :
    inducedEdgeWeight edges weight small ≤
      inducedEdgeWeight edges weight large := by
  classical
  unfold inducedEdgeWeight
  apply Finset.sum_le_sum
  intro edge hedge
  by_cases hsmall : edge.1 ∈ small ∧ edge.2 ∈ small
  · have hlarge : edge.1 ∈ large ∧ edge.2 ∈ large :=
      ⟨hsubset hsmall.1, hsubset hsmall.2⟩
    simp [hsmall, hlarge]
  · by_cases hlarge : edge.1 ∈ large ∧ edge.2 ∈ large
    · simp [hsmall, hlarge, hweight edge hedge]
    · simp [hsmall, hlarge]

/-- Maior peso induzido entre conjuntos de cardinalidade exatamente `k`. -/
noncomputable def exactGraphWeight {ι : Type*} [Fintype ι]
    (edges : Finset (ι × ι)) (weight : ι × ι → ℝ)
    (k : ℕ) (hk : k ≤ Fintype.card ι) : ℝ :=
  ((Finset.univ : Finset ι).powersetCard k).sup'
    (Finset.powersetCard_nonempty_of_le (by simpa using hk))
    (inducedEdgeWeight edges weight)

/-- Densidade ótima com cardinalidade exatamente `k`. -/
noncomputable def exactGraphDensity {ι : Type*} [Fintype ι]
    (edges : Finset (ι × ι)) (weight : ι × ι → ℝ)
    (k : ℕ) (hk : k ≤ Fintype.card ι) : ℝ :=
  exactGraphWeight edges weight k hk / (k : ℝ)

theorem inducedEdgeWeight_le_exactGraphWeight {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (weight : ι × ι → ℝ)
    (vertices : Finset ι) (k : ℕ) (hk : k ≤ Fintype.card ι)
    (hcard : vertices.card = k) :
    inducedEdgeWeight edges weight vertices ≤
      exactGraphWeight edges weight k hk := by
  unfold exactGraphWeight
  apply Finset.le_sup'
  simp [hcard]

theorem exists_exactGraphWeight_set {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (weight : ι × ι → ℝ)
    (k : ℕ) (hk : k ≤ Fintype.card ι) :
    ∃ vertices : Finset ι,
      vertices.card = k ∧
      inducedEdgeWeight edges weight vertices =
        exactGraphWeight edges weight k hk := by
  unfold exactGraphWeight
  let family := (Finset.univ : Finset ι).powersetCard k
  have hfamily : family.Nonempty :=
    Finset.powersetCard_nonempty_of_le (by simpa [family] using hk)
  obtain ⟨vertices, hvertices, hmax⟩ :=
    Finset.exists_mem_eq_sup' hfamily (inducedEdgeWeight edges weight)
  refine ⟨vertices, ?_, hmax.symm⟩
  exact (Finset.mem_powersetCard.mp hvertices).2

/-- Soma exata dos pesos induzidos sobre todos os subconjuntos de tamanho
`k`: cada aresta sem laço sobrevive em `choose (l-2) (k-2)` subconjuntos. -/
theorem sum_inducedEdgeWeight_powersetCard {ι : Type*}
    [DecidableEq ι]
    (edges : Finset (ι × ι)) (weight : ι × ι → ℝ)
    (ambient : Finset ι) (k : ℕ)
    (hk : 2 ≤ k) (hkl : k ≤ ambient.card)
    (hloopless : ∀ edge ∈ edges, edge.1 ≠ edge.2) :
    (∑ vertices ∈ ambient.powersetCard k,
        inducedEdgeWeight edges weight vertices) =
      ((ambient.card - 2).choose (k - 2) : ℕ) *
        inducedEdgeWeight edges weight ambient := by
  classical
  let count : ℝ := ((ambient.card - 2).choose (k - 2) : ℕ)
  have hedge (edge : ι × ι) (hedge : edge ∈ edges) :
      (∑ vertices ∈ ambient.powersetCard k,
          if edge.1 ∈ vertices ∧ edge.2 ∈ vertices
          then weight edge else 0) =
        count *
          (if edge.1 ∈ ambient ∧ edge.2 ∈ ambient
            then weight edge else 0) := by
    by_cases hambient : edge.1 ∈ ambient ∧ edge.2 ∈ ambient
    · have hfixed : ({edge.1, edge.2} : Finset ι) ⊆ ambient := by
        intro vertex hvertex
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvertex
        rcases hvertex with rfl | rfl
        · exact hambient.1
        · exact hambient.2
      have hfixedCard : ({edge.1, edge.2} : Finset ι).card = 2 := by
        simp [hloopless edge hedge]
      have hsum := sum_if_subset_powersetCard
        ambient ({edge.1, edge.2} : Finset ι) k (weight edge)
        hfixed (by simpa [hfixedCard] using hk)
      have hsubsetIff (vertices : Finset ι) :
          ({edge.1, edge.2} : Finset ι) ⊆ vertices ↔
            edge.1 ∈ vertices ∧ edge.2 ∈ vertices := by
        constructor
        · intro h
          exact ⟨h (by simp), h (by simp)⟩
        · intro h vertex hvertex
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvertex
          rcases hvertex with rfl | rfl
          · exact h.1
          · exact h.2
      simpa only [count, hambient, if_pos, hfixedCard,
        hsubsetIff] using hsum
    · have hnone : ∀ vertices ∈ ambient.powersetCard k,
          ¬ (edge.1 ∈ vertices ∧ edge.2 ∈ vertices) := by
        intro vertices hvertices hboth
        have hsubset := (Finset.mem_powersetCard.mp hvertices).1
        exact hambient ⟨hsubset hboth.1, hsubset hboth.2⟩
      simp only [hambient, if_false, mul_zero]
      apply Finset.sum_eq_zero
      intro vertices hvertices
      simp [hnone vertices hvertices]
  calc
    (∑ vertices ∈ ambient.powersetCard k,
        inducedEdgeWeight edges weight vertices) =
        ∑ vertices ∈ ambient.powersetCard k,
          ∑ edge ∈ edges,
            if edge.1 ∈ vertices ∧ edge.2 ∈ vertices
            then weight edge else 0 := by
      apply Finset.sum_congr rfl
      intro vertices hvertices
      unfold inducedEdgeWeight
      apply Finset.sum_congr rfl
      intro edge hedgeMember
      split_ifs <;> rfl
    _ = ∑ edge ∈ edges,
          ∑ vertices ∈ ambient.powersetCard k,
            if edge.1 ∈ vertices ∧ edge.2 ∈ vertices
            then weight edge else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ edge ∈ edges,
          count *
            (if edge.1 ∈ ambient ∧ edge.2 ∈ ambient
              then weight edge else 0) := by
      apply Finset.sum_congr rfl
      intro edge hedgeMember
      exact hedge edge hedgeMember
    _ = count * inducedEdgeWeight edges weight ambient := by
      unfold inducedEdgeWeight
      symm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro edge hedgeMember
      split_ifs <;> rfl
    _ = ((ambient.card - 2).choose (k - 2) : ℕ) *
        inducedEdgeWeight edges weight ambient := rfl

/-- Restrição adicional de cardinalidade fixa: completar um conjunto
ótimo de tamanho `k` até `l` não reduz seu peso induzido. Portanto
`D_k ≤ (l/k) D_l`. Esta desigualdade fica invisível no perfil acumulado. -/
theorem exactGraphDensity_upper_order {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (weight : ι × ι → ℝ)
    (k l : ℕ) (hk : 1 ≤ k) (hkl : k ≤ l)
    (hl : l ≤ Fintype.card ι)
    (hweight : ∀ edge ∈ edges, 0 ≤ weight edge) :
    exactGraphDensity edges weight k (hkl.trans hl) ≤
      ((l : ℝ) / k) * exactGraphDensity edges weight l hl := by
  classical
  obtain ⟨small, hsmallCard, hsmallOptimal⟩ :=
    exists_exactGraphWeight_set edges weight k (hkl.trans hl)
  obtain ⟨large, hsmallLarge, hlargeUniv, hlargeCard⟩ :=
    Finset.exists_subsuperset_card_eq
      (show small ⊆ (Finset.univ : Finset ι) by simp)
      (by omega : small.card ≤ l)
      (by simpa using hl)
  have hmonotone := inducedEdgeWeight_mono
    edges weight small large hweight hsmallLarge
  have hlargeBound := inducedEdgeWeight_le_exactGraphWeight
    edges weight large l hl hlargeCard
  have hweightBound : exactGraphWeight edges weight k (hkl.trans hl) ≤
      exactGraphWeight edges weight l hl := by
    rw [← hsmallOptimal]
    exact hmonotone.trans hlargeBound
  have hkReal : 0 < (k : ℝ) := by exact_mod_cast hk
  have hlReal : 0 < (l : ℝ) := by exact_mod_cast hk.trans hkl
  unfold exactGraphDensity
  apply (div_le_iff₀ hkReal).2
  calc
    exactGraphWeight edges weight k (hkl.trans hl) ≤
        exactGraphWeight edges weight l hl := hweightBound
    _ = ((l : ℝ) / k) *
        (exactGraphWeight edges weight l hl / (l : ℝ)) * (k : ℝ) := by
      field_simp [ne_of_gt hkReal, ne_of_gt hlReal]
      ring

/-- Primeira metade da restrição de cardinalidade fixa. A dupla contagem
das arestas preservadas por subconjuntos uniformes fornece
`((k-1)/(l-1)) D_l ≤ D_k`. -/
theorem exactGraphDensity_lower_order {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (weight : ι × ι → ℝ)
    (k l : ℕ) (hk : 2 ≤ k) (hkl : k ≤ l)
    (hl : l ≤ Fintype.card ι)
    (hloopless : ∀ edge ∈ edges, edge.1 ≠ edge.2) :
    (((k : ℝ) - 1) / ((l : ℝ) - 1)) *
        exactGraphDensity edges weight l hl ≤
      exactGraphDensity edges weight k (hkl.trans hl) := by
  classical
  obtain ⟨large, hlargeCard, hlargeOptimal⟩ :=
    exists_exactGraphWeight_set edges weight l hl
  let family := large.powersetCard k
  have hfamilyNonempty : family.Nonempty :=
    Finset.powersetCard_nonempty_of_le (by simpa [hlargeCard] using hkl)
  have hmemberBound : ∀ vertices ∈ family,
      inducedEdgeWeight edges weight vertices ≤
        exactGraphWeight edges weight k (hkl.trans hl) := by
    intro vertices hvertices
    have hcard := (Finset.mem_powersetCard.mp hvertices).2
    exact inducedEdgeWeight_le_exactGraphWeight
      edges weight vertices k (hkl.trans hl) hcard
  have hsumUpper :
      (∑ vertices ∈ family,
          inducedEdgeWeight edges weight vertices) ≤
        (family.card : ℕ) *
          exactGraphWeight edges weight k (hkl.trans hl) := by
    calc
      (∑ vertices ∈ family,
          inducedEdgeWeight edges weight vertices) ≤
          ∑ _vertices ∈ family,
            exactGraphWeight edges weight k (hkl.trans hl) := by
        exact Finset.sum_le_sum hmemberBound
      _ = (family.card : ℕ) *
          exactGraphWeight edges weight k (hkl.trans hl) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hsumExact := sum_inducedEdgeWeight_powersetCard
    edges weight large k hk (by simpa [hlargeCard] using hkl) hloopless
  have hfamilyCard : family.card = l.choose k := by
    dsimp [family]
    rw [Finset.card_powersetCard, hlargeCard]
  have hpairCountRewrite :
      ((large.card - 2).choose (k - 2) : ℝ) =
        ((l - 2).choose (k - 2) : ℕ) := by
    rw [hlargeCard]
  have haggregate :
      ((l - 2).choose (k - 2) : ℕ) *
          exactGraphWeight edges weight l hl ≤
        (l.choose k : ℕ) *
          exactGraphWeight edges weight k (hkl.trans hl) := by
    calc
      ((l - 2).choose (k - 2) : ℕ) *
          exactGraphWeight edges weight l hl =
          ((large.card - 2).choose (k - 2) : ℝ) *
            inducedEdgeWeight edges weight large := by
        rw [hpairCountRewrite, hlargeOptimal]
      _ = ∑ vertices ∈ family,
          inducedEdgeWeight edges weight vertices := by
        exact hsumExact.symm
      _ ≤ (family.card : ℕ) *
          exactGraphWeight edges weight k (hkl.trans hl) := hsumUpper
      _ = (l.choose k : ℕ) *
          exactGraphWeight edges weight k (hkl.trans hl) := by
        rw [hfamilyCard]
  let pairCount : ℝ := ((l - 2).choose (k - 2) : ℕ)
  let subsetCount : ℝ := (l.choose k : ℕ)
  have hpairPositive : 0 < pairCount := by
    dsimp [pairCount]
    exact_mod_cast Nat.choose_pos (by omega : k - 2 ≤ l - 2)
  have hsubsetPositive : 0 < subsetCount := by
    dsimp [subsetCount]
    exact_mod_cast Nat.choose_pos hkl
  have hfirst := pair_choose_cross_identity l k hk hkl
  have hsecond := Nat.succ_mul_choose_eq (l - 1) (k - 1)
  have hsecond' : l * (l - 1).choose (k - 1) =
      k * l.choose k := by
    simpa only [show l - 1 + 1 = l by omega,
      show k - 1 + 1 = k by omega, Nat.succ_eq_add_one,
      Nat.mul_comm] using hsecond
  have hcrossNat : l * (l - 1) * (l - 2).choose (k - 2) =
      k * (k - 1) * l.choose k := by
    calc
      l * (l - 1) * (l - 2).choose (k - 2) =
          l * ((l - 1) * (l - 2).choose (k - 2)) := by ring
      _ = l * ((k - 1) * (l - 1).choose (k - 1)) := by rw [hfirst]
      _ = (k - 1) * (l * (l - 1).choose (k - 1)) := by ring
      _ = (k - 1) * (k * l.choose k) := by rw [hsecond']
      _ = k * (k - 1) * l.choose k := by ring
  have hkReal : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlReal : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hlMinusOne : 0 < (l : ℝ) - 1 := by
    have hlAtLeastTwo : (2 : ℝ) ≤ l := by
      exact_mod_cast (show 2 ≤ l by omega)
    linarith
  have hcross : (l : ℝ) * ((l : ℝ) - 1) * pairCount =
      (k : ℝ) * ((k : ℝ) - 1) * subsetCount := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hcrossNat
    norm_num only [Nat.cast_mul] at hcast
    rw [Nat.cast_sub (by omega : 1 ≤ l),
      Nat.cast_sub (by omega : 1 ≤ k)] at hcast
    simpa [pairCount, subsetCount] using hcast
  have hcoefficient :
      ((k : ℝ) * ((k : ℝ) - 1)) /
          ((l : ℝ) * ((l : ℝ) - 1)) =
        pairCount / subsetCount := by
    apply (div_eq_div_iff
      (mul_ne_zero (ne_of_gt hlReal) (ne_of_gt hlMinusOne))
      (ne_of_gt hsubsetPositive)).2
    nlinarith [hcross]
  have haggregateReal :
      pairCount * exactGraphWeight edges weight l hl ≤
        subsetCount * exactGraphWeight edges weight k (hkl.trans hl) := by
    simpa [pairCount, subsetCount] using haggregate
  have hscaled :
      (((k : ℝ) * ((k : ℝ) - 1)) /
        ((l : ℝ) * ((l : ℝ) - 1))) *
          exactGraphWeight edges weight l hl ≤
        exactGraphWeight edges weight k (hkl.trans hl) := by
    rw [hcoefficient]
    calc
      pairCount / subsetCount * exactGraphWeight edges weight l hl =
          (pairCount * exactGraphWeight edges weight l hl) /
            subsetCount := by ring
      _ ≤ exactGraphWeight edges weight k (hkl.trans hl) :=
        (div_le_iff₀ hsubsetPositive).2 (by
          nlinarith [haggregateReal])
  unfold exactGraphDensity
  apply (le_div_iff₀ hkReal).2
  have hrearrange :
      (((k : ℝ) - 1) / ((l : ℝ) - 1)) *
          (exactGraphWeight edges weight l hl / (l : ℝ)) * (k : ℝ) =
        (((k : ℝ) * ((k : ℝ) - 1)) /
          ((l : ℝ) * ((l : ℝ) - 1))) *
            exactGraphWeight edges weight l hl := by
    field_simp [ne_of_gt hkReal, ne_of_gt hlReal,
      ne_of_gt hlMinusOne]
    ring
  rw [hrearrange]
  exact hscaled

/-- Restrição bilateral completa para densidades de cardinalidade exata
em grafos ponderados finitos sem laços. -/
theorem exactGraphDensity_bilateral_order {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (weight : ι × ι → ℝ)
    (k l : ℕ) (hk : 2 ≤ k) (hkl : k ≤ l)
    (hl : l ≤ Fintype.card ι)
    (hweight : ∀ edge ∈ edges, 0 ≤ weight edge)
    (hloopless : ∀ edge ∈ edges, edge.1 ≠ edge.2) :
    (((k : ℝ) - 1) / ((l : ℝ) - 1)) *
        exactGraphDensity edges weight l hl ≤
      exactGraphDensity edges weight k (hkl.trans hl) ∧
    exactGraphDensity edges weight k (hkl.trans hl) ≤
      ((l : ℝ) / k) * exactGraphDensity edges weight l hl := by
  exact ⟨exactGraphDensity_lower_order
      edges weight k l hk hkl hl hloopless,
    exactGraphDensity_upper_order
      edges weight k l (by omega) hkl hl hweight⟩

end PerfisMinimax
