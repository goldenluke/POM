import PerfisMinimax.MinimaxVetorial

namespace PerfisMinimax

/-!
Especialização binomial da construção vetorial ao hipergrafo completo
`(r+1)`-uniforme com pesos constantes e pesos unitários nos vértices.
-/

/-- Hiperarestas do hipergrafo completo de ordem `d`. -/
noncomputable def completeUniformHyperedges (ι : Type*) [Fintype ι]
    (d : ℕ) : Finset (Finset ι) := by
  classical
  exact Finset.univ.powersetCard d

/-- O peso induzido do hipergrafo completo é o coeficiente binomial da
cardinalidade do conjunto, multiplicado pelo peso comum. -/
theorem inducedHyperedgeWeight_completeUniform {ι : Type*}
    [Fintype ι]
    (d : ℕ) (weight : ℝ) (vertices : Finset ι) :
    inducedHyperedgeWeight (completeUniformHyperedges ι d)
        (fun _ => weight) vertices =
      (vertices.card.choose d : ℕ) * weight := by
  classical
  unfold inducedHyperedgeWeight completeUniformHyperedges
  change (∑ edge in Finset.univ.powersetCard d,
    if edge ⊆ vertices then weight else 0) = _
  rw [← Finset.sum_filter]
  have hfilter :
      (Finset.univ.powersetCard d).filter
          (fun edge => edge ⊆ vertices) =
        vertices.powersetCard d := by
    ext edge
    simp only [Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hcard, hsubset⟩
      exact ⟨hsubset, hcard⟩
    · rintro ⟨hsubset, hcard⟩
      exact ⟨hcard, hsubset⟩
  rw [hfilter, Finset.sum_const, nsmul_eq_mul,
    Finset.card_powersetCard]

/-- Com pesos unitários, a massa de um conjunto é sua cardinalidade. -/
theorem weightedVertexMass_one {ι : Type*} [Fintype ι]
    (vertices : Finset ι) :
    weightedVertexMass (fun _ : ι => (1 : ℝ)) vertices = vertices.card := by
  classical
  simp [weightedVertexMass]

/-- Identidade binomial que transforma a densidade de hiperarestas de ordem
`r+1` na forma usada pelo perfil vetorial. -/
theorem choose_succ_div_card {cardinality r : ℕ}
    (hcardinality : 1 ≤ cardinality) :
    (cardinality.choose (r + 1) : ℝ) / cardinality =
      ((cardinality - 1).choose r : ℝ) / (r + 1) := by
  have hsuccPred : (cardinality - 1) + 1 = cardinality := by omega
  have hnat := Nat.succ_mul_choose_eq (cardinality - 1) r
  simp only [Nat.succ_eq_add_one, hsuccPred] at hnat
  have hreal :
      (cardinality : ℝ) * ((cardinality - 1).choose r : ℝ) =
        (cardinality.choose (r + 1) : ℝ) * (r + 1 : ℝ) := by
    exact_mod_cast hnat
  have hcardinalityPos : (0 : ℝ) < cardinality := by
    exact_mod_cast (show 0 < cardinality by omega)
  have hrPos : (0 : ℝ) < r + 1 := by positivity
  field_simp [ne_of_gt hcardinalityPos, ne_of_gt hrPos]
  nlinarith

/-- Densidade exata de qualquer conjunto não vazio no hipergrafo completo. -/
theorem weightedInducedHypergraphDensity_completeUniform {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (r : ℕ) (weight : ℝ) (vertices : Finset ι)
    (hvertices : vertices.Nonempty) :
    weightedInducedHypergraphDensity
        (completeUniformHyperedges ι (r + 1)) (fun _ => weight)
        (fun _ => 1) vertices =
      (weight / (r + 1)) * ((vertices.card - 1).choose r : ℕ) := by
  unfold weightedInducedHypergraphDensity
  rw [inducedHyperedgeWeight_completeUniform,
    weightedVertexMass_one]
  have hcard : 1 ≤ vertices.card := Finset.one_le_card.mpr hvertices
  calc
    (vertices.card.choose (r + 1) : ℝ) * weight /
          (vertices.card : ℝ) =
        weight * ((vertices.card.choose (r + 1) : ℝ) /
          (vertices.card : ℝ)) := by ring
    _ = weight *
        (((vertices.card - 1).choose r : ℝ) / (r + 1 : ℝ)) := by
      rw [choose_succ_div_card (cardinality := vertices.card)
        (r := r) hcard]
    _ = (weight / (r + 1)) *
        ((vertices.card - 1).choose r : ℕ) := by ring

/-- Perfil binomial exato do hipergrafo completo ponderado. -/
theorem maximumWeightedHypergraphDensityUpTo_completeUniform {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (r k : ℕ) (weight : ℝ) (hweight : 0 ≤ weight)
    (hk : 1 ≤ k) (hkcard : k ≤ Fintype.card ι) :
    maximumWeightedHypergraphDensityUpTo
        (completeUniformHyperedges ι (r + 1)) (fun _ => weight)
        (fun _ => 1) k hk =
      (weight / (r + 1)) * ((k - 1).choose r : ℕ) := by
  classical
  let family := nonemptyVertexSetsUpTo ι k
  have hfamily : family.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨{i}, by simp [family, nonemptyVertexSetsUpTo, hk]⟩
  unfold maximumWeightedHypergraphDensityUpTo
  apply le_antisymm
  · rw [Finset.sup'_le_iff hfamily]
    intro vertices hverticesFamily
    have hadmissible : vertices.Nonempty ∧ vertices.card ≤ k := by
      simpa [family, nonemptyVertexSetsUpTo] using hverticesFamily
    rw [weightedInducedHypergraphDensity_completeUniform r weight
      vertices hadmissible.1]
    have hpred : vertices.card - 1 ≤ k - 1 :=
      Nat.sub_le_sub_right hadmissible.2 1
    have hchoose : (vertices.card - 1).choose r ≤ (k - 1).choose r :=
      Nat.choose_le_choose r hpred
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast hchoose)
      (div_nonneg hweight (by positivity))
  · have hunivCard : (Finset.univ : Finset ι).card = Fintype.card ι :=
      Finset.card_univ
    have hpowerset :
        ((Finset.univ : Finset ι).powersetCard k).Nonempty := by
      rw [Finset.powersetCard_nonempty, hunivCard]
      exact hkcard
    obtain ⟨vertices, hverticesPowerset⟩ := hpowerset
    have hverticesData := Finset.mem_powersetCard.mp hverticesPowerset
    have hverticesNonempty : vertices.Nonempty := by
      apply Finset.card_pos.mp
      rw [hverticesData.2]
      omega
    have hverticesFamily : vertices ∈ family := by
      simp [family, nonemptyVertexSetsUpTo, hverticesNonempty,
        hverticesData.2]
    calc
      (weight / (r + 1)) * ((k - 1).choose r : ℕ) =
          weightedInducedHypergraphDensity
            (completeUniformHyperedges ι (r + 1)) (fun _ => weight)
            (fun _ => 1) vertices := by
        rw [weightedInducedHypergraphDensity_completeUniform r weight
          vertices hverticesNonempty, hverticesData.2]
      _ ≤ family.sup' hfamily
          (weightedInducedHypergraphDensity
            (completeUniformHyperedges ι (r + 1)) (fun _ => weight)
            (fun _ => 1)) := Finset.le_sup' _ hverticesFamily

/-- A especialização do perfil vetorial geral recupera a fórmula binomial
fechada do hipergrafo completo. -/
theorem maximumVectorSubfamilyValueUpTo_completeUniform {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (r k : ℕ) (weight : ℝ) (hweight : 0 ≤ weight)
    (hk : 1 ≤ k) (hkcard : k ≤ Fintype.card ι) :
    maximumVectorSubfamilyValueUpTo
        (completeUniformHyperedges ι (r + 1)) (fun _ => weight)
        (fun _ => 1) k hk =
      (weight / (r + 1)) * ((k - 1).choose r : ℕ) := by
  rw [maximumVectorSubfamilyValueUpTo_eq_densityUpTo]
  exact maximumWeightedHypergraphDensityUpTo_completeUniform
    r k weight hweight hk hkcard

end PerfisMinimax
