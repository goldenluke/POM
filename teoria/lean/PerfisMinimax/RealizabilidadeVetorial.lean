import PerfisMinimax.PerfilVetorialCompleto
import PerfisMinimax.Realizabilidade

namespace PerfisMinimax

/-!
Caracterização numérica e construção inversa ampliada dos perfis vetoriais de
dimensão `r`. A normalização relevante é
`q k / choose (k-1) r` a partir da primeira ordem potencialmente positiva
`r+1`.
-/

/-- Condições globais do perfil vetorial ampliado em dimensão `r`. -/
def IsExpandedVectorProfile (r n : ℕ) (q : ℕ → ℝ) : Prop :=
  q 1 = 0 ∧
  (∀ k, 1 ≤ k → k ≤ n → 0 ≤ q k) ∧
  (∀ k l, 1 ≤ k → k ≤ l → l ≤ n → q k ≤ q l) ∧
  (∀ k l, r + 1 ≤ k → k ≤ l → l ≤ n →
    q l / ((l - 1).choose r : ℕ) ≤
      q k / ((k - 1).choose r : ℕ))

/-- Condições adjacentes equivalentes para o perfil vetorial ampliado. -/
def IsExpandedVectorProfileLocal (r n : ℕ) (q : ℕ → ℝ) : Prop :=
  q 1 = 0 ∧
  (∀ k, 1 ≤ k → k ≤ n → 0 ≤ q k) ∧
  (∀ k, 1 ≤ k → k < n → q k ≤ q (k + 1)) ∧
  (∀ k, r + 1 ≤ k → k < n →
    q (k + 1) / (k.choose r : ℕ) ≤
      q k / ((k - 1).choose r : ℕ))

/-- As condições globais e adjacentes são equivalentes. -/
theorem isExpandedVectorProfile_iff_local (r n : ℕ) (q : ℕ → ℝ) :
    IsExpandedVectorProfile r n q ↔
      IsExpandedVectorProfileLocal r n q := by
  constructor
  · rintro ⟨hzero, hnonneg, hmono, hratio⟩
    refine ⟨hzero, hnonneg, ?_, ?_⟩
    · intro k hk hkn
      exact hmono k (k + 1) hk (by omega) (by omega)
    · intro k hk hkn
      simpa using hratio k (k + 1) hk (by omega) (by omega)
  · rintro ⟨hzero, hnonneg, hmono, hratio⟩
    refine ⟨hzero, hnonneg, ?_, ?_⟩
    · intro k l hk hkl hln
      apply le_of_adjacent_le q hkl
      intro j hkj hjl
      exact hmono j (hk.trans hkj) (hjl.trans_le hln)
    · intro k l hk hkl hln
      let normalized : ℕ → ℝ := fun j =>
        q j / ((j - 1).choose r : ℕ)
      apply le_of_adjacent_ge normalized hkl
      intro j hkj hjl
      dsimp [normalized]
      have hj : r + 1 ≤ j := hk.trans hkj
      have hjn : j < n := hjl.trans_le hln
      simpa using hratio j hj hjn

/-- Dimensão usada pelo bloco que satura na ordem `j`. -/
def vectorBlockDimension (r j : ℕ) : ℕ := min r (j - 1)

/-- Perfil de um bloco completo que atinge `q j` na ordem `j`. -/
noncomputable def vectorExtremalBlockValue
    (r : ℕ) (q : ℕ → ℝ) (k j : ℕ) : ℝ :=
  q j *
    ((min k j - 1).choose (vectorBlockDimension r j) : ℕ) /
    ((j - 1).choose (vectorBlockDimension r j) : ℕ)

/-- Envelope dos blocos vetoriais de ordens `2,...,n`. -/
noncomputable def vectorExtremalEnvelope
    (r : ℕ) (q : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    (Finset.Icc 2 n).sup'
      (by simpa using Finset.nonempty_Icc.mpr hn)
      (vectorExtremalBlockValue r q k)
  else 0

/-- O denominador binomial de todo bloco admissível é estritamente positivo. -/
theorem vectorBlockDenominator_pos (r j : ℕ) :
    0 < (j - 1).choose (vectorBlockDimension r j) := by
  apply Nat.choose_pos
  unfold vectorBlockDimension
  exact min_le_right _ _

/-- Cada bloco atinge exatamente sua coordenada de saturação. -/
theorem vectorExtremalBlockValue_self
    (r : ℕ) (q : ℕ → ℝ) (j : ℕ) :
    vectorExtremalBlockValue r q j j = q j := by
  unfold vectorExtremalBlockValue
  simp only [min_self]
  have hden :
      ((j - 1).choose (vectorBlockDimension r j) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (vectorBlockDenominator_pos r j)
  field_simp [hden]

/-- Antes da dimensão do bloco, a contribuição binomial é nula. -/
theorem vectorExtremalBlockValue_zero_of_order_le_dimension
    (r : ℕ) (q : ℕ → ℝ) (k j : ℕ)
    (hk : 1 ≤ k) (hkj : k < j) (hkr : k ≤ r) :
    vectorExtremalBlockValue r q k j = 0 := by
  have hmin : min k j = k := min_eq_left (Nat.le_of_lt hkj)
  have hdimension : k - 1 < vectorBlockDimension r j := by
    unfold vectorBlockDimension
    rw [lt_min_iff]
    constructor <;> omega
  unfold vectorExtremalBlockValue
  rw [hmin, Nat.choose_eq_zero_of_lt hdimension]
  norm_num

/-- Todo bloco canônico fica abaixo da coordenada-alvo na ordem observada. -/
theorem vectorExtremalBlockValue_le_target
    {r n k j : ℕ} {q : ℕ → ℝ}
    (hq : IsExpandedVectorProfile r n q)
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (hj : 2 ≤ j) (hjn : j ≤ n) :
    vectorExtremalBlockValue r q k j ≤ q k := by
  rcases hq with ⟨hzero, hnonneg, hmono, hratio⟩
  by_cases hjk : j ≤ k
  · have hmin : min k j = j := min_eq_right hjk
    unfold vectorExtremalBlockValue
    rw [hmin]
    have hden :
        ((j - 1).choose (vectorBlockDimension r j) : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt (vectorBlockDenominator_pos r j)
    rw [mul_div_cancel_right₀ _ hden]
    exact hmono j k (by omega) hjk hkn
  · have hkj : k < j := Nat.lt_of_not_ge hjk
    by_cases hkr : k ≤ r
    · rw [vectorExtremalBlockValue_zero_of_order_le_dimension
        r q k j hk hkj hkr]
      exact hnonneg k hk hkn
    · have hrk : r + 1 ≤ k := by omega
      have hrj : r ≤ j - 1 := by omega
      have hdimension : vectorBlockDimension r j = r := by
        exact min_eq_left hrj
      have hmin : min k j = k := min_eq_left (Nat.le_of_lt hkj)
      have hkchoosePos : 0 < (k - 1).choose r :=
        Nat.choose_pos (by omega)
      have hjchoosePos : 0 < (j - 1).choose r :=
        Nat.choose_pos (by omega)
      have hnormalized := hratio k j hrk (Nat.le_of_lt hkj) hjn
      unfold vectorExtremalBlockValue
      rw [hdimension, hmin]
      calc
        q j * ((k - 1).choose r : ℕ) /
              ((j - 1).choose r : ℕ) =
            (q j / ((j - 1).choose r : ℕ)) *
              ((k - 1).choose r : ℕ) := by ring
        _ ≤ (q k / ((k - 1).choose r : ℕ)) *
              ((k - 1).choose r : ℕ) :=
          mul_le_mul_of_nonneg_right hnormalized (by positivity)
        _ = q k := by
          field_simp [show ((k - 1).choose r : ℝ) ≠ 0 by
            exact_mod_cast ne_of_gt hkchoosePos]

/-- Construção inversa vetorial: o envelope canônico reproduz exatamente o
perfil prescrito em todas as ordens `1,...,n`. -/
theorem vectorExtremalEnvelope_eq_target
    {r n k : ℕ} {q : ℕ → ℝ}
    (hr : 1 ≤ r) (hn : 2 ≤ n)
    (hq : IsExpandedVectorProfile r n q)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    vectorExtremalEnvelope r q n k = q k := by
  rw [vectorExtremalEnvelope, dif_pos hn]
  let family := Finset.Icc 2 n
  have hfamily : family.Nonempty := by
    simpa [family] using Finset.nonempty_Icc.mpr hn
  by_cases hkone : k = 1
  · subst k
    apply le_antisymm
    · rw [Finset.sup'_le_iff hfamily]
      intro j hjFamily
      have hj := Finset.mem_Icc.mp hjFamily
      rw [vectorExtremalBlockValue_zero_of_order_le_dimension
        r q 1 j (by omega) (by omega) (by omega)]
      rw [hq.1]
    · rw [hq.1]
      have htwo : 2 ∈ family := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
      calc
        (0 : ℝ) = vectorExtremalBlockValue r q 1 2 := by
          rw [vectorExtremalBlockValue_zero_of_order_le_dimension
            r q 1 2 (by omega) (by omega) (by omega)]
        _ ≤ family.sup' hfamily (vectorExtremalBlockValue r q 1) :=
          Finset.le_sup' _ htwo
  · have hk2 : 2 ≤ k := by omega
    apply le_antisymm
    · rw [Finset.sup'_le_iff hfamily]
      intro j hjFamily
      have hj := Finset.mem_Icc.mp hjFamily
      exact vectorExtremalBlockValue_le_target hq hk hkn
        hj.1 hj.2
    · calc
        q k = vectorExtremalBlockValue r q k k :=
          (vectorExtremalBlockValue_self r q k).symm
        _ ≤ family.sup' hfamily (vectorExtremalBlockValue r q k) := by
          exact Finset.le_sup' _ (Finset.mem_Icc.mpr ⟨hk2, hkn⟩)

/-- Testemunha canônica da construção inversa ampliada. -/
theorem exists_vector_extremal_inverse
    {r n : ℕ} {q : ℕ → ℝ}
    (hr : 1 ≤ r) (hn : 2 ≤ n)
    (hq : IsExpandedVectorProfile r n q) :
    ∀ k, 1 ≤ k → k ≤ n →
      q k = vectorExtremalEnvelope r q n k := by
  intro k hk hkn
  exact (vectorExtremalEnvelope_eq_target hr hn hq hk hkn).symm

/-- Identidade cruzada adjacente dos coeficientes binomiais. -/
theorem adjacent_choose_cross_identity {r k : ℕ} (hrk : r + 1 ≤ k) :
    (k - 1).choose r * k = k.choose r * (k - r) := by
  have h := Nat.choose_mul_succ_eq (k - 1) r
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using h

/-- A desigualdade adjacente de razões binomiais equivale à forma linear
`(k-r) q(k+1) ≤ k q(k)`. -/
theorem vectorAdjacentRatio_iff_cross
    (r k : ℕ) (q : ℕ → ℝ) (hrk : r + 1 ≤ k) :
    q (k + 1) / (k.choose r : ℕ) ≤
        q k / ((k - 1).choose r : ℕ) ↔
      ((k - r : ℕ) : ℝ) * q (k + 1) ≤ (k : ℝ) * q k := by
  have hApos : (0 : ℝ) < ((k - 1).choose r : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ k - 1)
  have hBpos : (0 : ℝ) < (k.choose r : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ k)
  have hcrossNat := adjacent_choose_cross_identity hrk
  have hcross :
      (((k - 1).choose r : ℕ) : ℝ) * (k : ℝ) =
        (k.choose r : ℕ) * ((k - r : ℕ) : ℝ) := by
    exact_mod_cast hcrossNat
  have hkpos : (0 : ℝ) < k := by
    exact_mod_cast (show 0 < k by omega)
  rw [div_le_div_iff₀ hBpos hApos]
  constructor
  · intro h
    apply (mul_le_mul_left hBpos).mp
    calc
      ((k.choose r : ℕ) : ℝ) *
            (((k - r : ℕ) : ℝ) * q (k + 1)) =
          (((k.choose r : ℕ) : ℝ) * ((k - r : ℕ) : ℝ)) *
            q (k + 1) := by ring
      _ = ((((k - 1).choose r : ℕ) : ℝ) * (k : ℝ)) *
            q (k + 1) := by rw [hcross]
      _ = (k : ℝ) *
            (q (k + 1) * (((k - 1).choose r : ℕ) : ℝ)) := by ring
      _ ≤ (k : ℝ) *
          (q k * ((k.choose r : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h hkpos.le
      _ = ((k.choose r : ℕ) : ℝ) * ((k : ℝ) * q k) := by
        ring
  · intro h
    apply (mul_le_mul_left hkpos).mp
    calc
      (k : ℝ) *
            (q (k + 1) * (((k - 1).choose r : ℕ) : ℝ)) =
          ((((k - 1).choose r : ℕ) : ℝ) * (k : ℝ)) *
            q (k + 1) := by ring
      _ = (((k.choose r : ℕ) : ℝ) * ((k - r : ℕ) : ℝ)) *
            q (k + 1) := by rw [hcross]
      _ = ((k.choose r : ℕ) : ℝ) *
            (((k - r : ℕ) : ℝ) * q (k + 1)) := by ring
      _ ≤ ((k.choose r : ℕ) : ℝ) * ((k : ℝ) * q k) :=
        mul_le_mul_of_nonneg_left h hBpos.le
      _ = (k : ℝ) * (q k * ((k.choose r : ℕ) : ℝ)) := by
        ring

/-- Forma operacional da restrição de dimensão. -/
def SatisfiesVectorDimensionBound (r n : ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ k, r + 1 ≤ k → k < n →
    ((k - r : ℕ) : ℝ) * q (k + 1) ≤ (k : ℝ) * q k

/-- A parte binomial local da caracterização é exatamente a restrição linear
de dimensão. -/
theorem vectorRatioCondition_iff_dimensionBound
    (r n : ℕ) (q : ℕ → ℝ) :
    (∀ k, r + 1 ≤ k → k < n →
      q (k + 1) / (k.choose r : ℕ) ≤
        q k / ((k - 1).choose r : ℕ)) ↔
      SatisfiesVectorDimensionBound r n q := by
  constructor
  · intro h k hrk hkn
    exact (vectorAdjacentRatio_iff_cross r k q hrk).1 (h k hrk hkn)
  · intro h k hrk hkn
    exact (vectorAdjacentRatio_iff_cross r k q hrk).2 (h k hrk hkn)

/-- Reformulação completa das condições locais usando apenas desigualdades
lineares na sequência do perfil. -/
theorem isExpandedVectorProfileLocal_iff_dimensionBound
    (r n : ℕ) (q : ℕ → ℝ) :
    IsExpandedVectorProfileLocal r n q ↔
      q 1 = 0 ∧
      (∀ k, 1 ≤ k → k ≤ n → 0 ≤ q k) ∧
      (∀ k, 1 ≤ k → k < n → q k ≤ q (k + 1)) ∧
      SatisfiesVectorDimensionBound r n q := by
  unfold IsExpandedVectorProfileLocal
  constructor
  · rintro ⟨hzero, hnonneg, hmono, hratio⟩
    exact ⟨hzero, hnonneg, hmono,
      (vectorRatioCondition_iff_dimensionBound r n q).1 hratio⟩
  · rintro ⟨hzero, hnonneg, hmono, hbound⟩
    exact ⟨hzero, hnonneg, hmono,
      (vectorRatioCondition_iff_dimensionBound r n q).2 hbound⟩

/-- Dimensões positivas até `n` que satisfazem a restrição do perfil. -/
noncomputable def admissibleVectorDimensions
    (n : ℕ) (q : ℕ → ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter fun r =>
    SatisfiesVectorDimensionBound r n q

/-- A dimensão `n` sempre é admissível: nessa ordem a condição é vazia. -/
theorem top_dimension_admissible
    (n : ℕ) (q : ℕ → ℝ) (hn : 1 ≤ n) :
    n ∈ admissibleVectorDimensions n q := by
  classical
  simp only [admissibleVectorDimensions, Finset.mem_filter,
    Finset.mem_Icc, le_rfl, and_true]
  refine ⟨hn, ?_⟩
  intro k hnk hkn
  omega

/-- Dimensão convexa mínima ampliada definida pela menor dimensão admissível. -/
noncomputable def minimumExpandedVectorDimension
    (n : ℕ) (q : ℕ → ℝ) (hn : 1 ≤ n) : ℕ :=
  (admissibleVectorDimensions n q).min'
    ⟨n, top_dimension_admissible n q hn⟩

/-- A dimensão mínima pertence ao conjunto admissível. -/
theorem minimumExpandedVectorDimension_mem
    (n : ℕ) (q : ℕ → ℝ) (hn : 1 ≤ n) :
    minimumExpandedVectorDimension n q hn ∈
      admissibleVectorDimensions n q := by
  unfold minimumExpandedVectorDimension
  exact Finset.min'_mem _ _

/-- Caracterização exata da dimensão mínima: ela é positiva, não excede `n`,
satisfaz todas as desigualdades e é menor que qualquer outra dimensão que as
satisfaça. -/
theorem minimumExpandedVectorDimension_spec
    (n : ℕ) (q : ℕ → ℝ) (hn : 1 ≤ n) :
    1 ≤ minimumExpandedVectorDimension n q hn ∧
    minimumExpandedVectorDimension n q hn ≤ n ∧
    SatisfiesVectorDimensionBound
      (minimumExpandedVectorDimension n q hn) n q ∧
    ∀ r, 1 ≤ r → r ≤ n → SatisfiesVectorDimensionBound r n q →
      minimumExpandedVectorDimension n q hn ≤ r := by
  classical
  have hmem := minimumExpandedVectorDimension_mem n q hn
  have hraw :
      (1 ≤ minimumExpandedVectorDimension n q hn ∧
        minimumExpandedVectorDimension n q hn ≤ n) ∧
        SatisfiesVectorDimensionBound
          (minimumExpandedVectorDimension n q hn) n q := by
    simpa [admissibleVectorDimensions] using hmem
  have hdata :
      1 ≤ minimumExpandedVectorDimension n q hn ∧
      minimumExpandedVectorDimension n q hn ≤ n ∧
      SatisfiesVectorDimensionBound
        (minimumExpandedVectorDimension n q hn) n q :=
    ⟨hraw.1.1, hraw.1.2, hraw.2⟩
  refine ⟨hdata.1, hdata.2.1, hdata.2.2, ?_⟩
  intro r hr hrn hbound
  apply Finset.min'_le
  simp [admissibleVectorDimensions, hr, hrn, hbound]

/-- Um bloco com coeficiente não negativo tem valor não negativo em toda
ordem. -/
theorem vectorExtremalBlockValue_nonneg
    (r : ℕ) (c : ℕ → ℝ) (k j : ℕ) (hc : 0 ≤ c j) :
    0 ≤ vectorExtremalBlockValue r c k j := by
  unfold vectorExtremalBlockValue
  positivity

/-- Cada bloco não negativo é monótono na ordem observada. -/
theorem vectorExtremalBlockValue_mono
    (r : ℕ) (c : ℕ → ℝ) {k l j : ℕ}
    (hc : 0 ≤ c j) (hkl : k ≤ l) :
    vectorExtremalBlockValue r c k j ≤
      vectorExtremalBlockValue r c l j := by
  have hmin : min k j ≤ min l j := min_le_min hkl le_rfl
  have htop : min k j - 1 ≤ min l j - 1 :=
    Nat.sub_le_sub_right hmin 1
  have hchoose :
      (min k j - 1).choose (vectorBlockDimension r j) ≤
        (min l j - 1).choose (vectorBlockDimension r j) :=
    Nat.choose_le_choose _ htop
  unfold vectorExtremalBlockValue
  apply div_le_div_of_nonneg_right
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hchoose) hc
  · positivity

/-- Cada bloco de dimensão efetiva no máximo `r` satisfaz a desigualdade
binomial adjacente de dimensão `r`. -/
theorem vectorExtremalBlockValue_ratio_succ
    (r : ℕ) (c : ℕ → ℝ) {k j : ℕ}
    (hr : 1 ≤ r) (hc : 0 ≤ c j) (hrk : r + 1 ≤ k) :
    vectorExtremalBlockValue r c (k + 1) j /
        (k.choose r : ℕ) ≤
      vectorExtremalBlockValue r c k j /
        ((k - 1).choose r : ℕ) := by
  have hApos : (0 : ℝ) < ((k - 1).choose r : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ k - 1)
  have hBpos : (0 : ℝ) < (k.choose r : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ k)
  by_cases hjk : j ≤ k
  · have hminK : min k j = j := min_eq_right hjk
    have hminSucc : min (k + 1) j = j := min_eq_right (by omega)
    rw [show vectorExtremalBlockValue r c k j = c j by
      unfold vectorExtremalBlockValue
      rw [hminK]
      have hden :
          ((j - 1).choose (vectorBlockDimension r j) : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt (vectorBlockDenominator_pos r j)
      field_simp [hden],
      show vectorExtremalBlockValue r c (k + 1) j = c j by
        unfold vectorExtremalBlockValue
        rw [hminSucc]
        have hden :
            ((j - 1).choose (vectorBlockDimension r j) : ℝ) ≠ 0 := by
          exact_mod_cast ne_of_gt (vectorBlockDenominator_pos r j)
        field_simp [hden]]
    have hchoose : (k - 1).choose r ≤ k.choose r :=
      Nat.choose_le_choose r (by omega)
    exact div_le_div_of_nonneg_left hc hApos (by exact_mod_cast hchoose)
  · have hkj : k < j := Nat.lt_of_not_ge hjk
    have hdimension : vectorBlockDimension r j = r := by
      unfold vectorBlockDimension
      exact min_eq_left (by omega)
    have hminK : min k j = k := min_eq_left (Nat.le_of_lt hkj)
    have hminSucc : min (k + 1) j = k + 1 :=
      min_eq_left (by omega)
    have hDpos : (0 : ℝ) < ((j - 1).choose r : ℕ) := by
      exact_mod_cast Nat.choose_pos (by omega : r ≤ j - 1)
    unfold vectorExtremalBlockValue
    rw [hdimension, hminK, hminSucc]
    have hAne : ((k - 1).choose r : ℝ) ≠ 0 := ne_of_gt hApos
    have hBne : (k.choose r : ℝ) ≠ 0 := ne_of_gt hBpos
    apply le_of_eq
    field_simp [hAne, hBne, ne_of_gt hDpos]
    <;> ring

/-- Um envelope de blocos não negativos satisfaz todas as condições de um
perfil vetorial ampliado. -/
theorem vectorExtremalEnvelope_isExpandedVectorProfile
    {r n : ℕ} (c : ℕ → ℝ)
    (hr : 1 ≤ r) (hn : 2 ≤ n)
    (hc : ∀ j, 2 ≤ j → j ≤ n → 0 ≤ c j) :
    IsExpandedVectorProfile r n (vectorExtremalEnvelope r c n) := by
  rw [isExpandedVectorProfile_iff_local]
  let family := Finset.Icc 2 n
  have hfamily : family.Nonempty := by
    simpa [family] using Finset.nonempty_Icc.mpr hn
  have htwo : 2 ∈ family := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [vectorExtremalEnvelope, dif_pos hn]
    apply le_antisymm
    · rw [Finset.sup'_le_iff hfamily]
      intro j hjFamily
      have hj := Finset.mem_Icc.mp hjFamily
      rw [vectorExtremalBlockValue_zero_of_order_le_dimension
        r c 1 j (by omega) (by omega) (by omega)]
    · calc
        (0 : ℝ) = vectorExtremalBlockValue r c 1 2 := by
          rw [vectorExtremalBlockValue_zero_of_order_le_dimension
            r c 1 2 (by omega) (by omega) (by omega)]
        _ ≤ family.sup' hfamily (vectorExtremalBlockValue r c 1) :=
          Finset.le_sup' _ htwo
  · intro k hk hkn
    rw [vectorExtremalEnvelope, dif_pos hn]
    calc
      (0 : ℝ) ≤ vectorExtremalBlockValue r c k 2 :=
        vectorExtremalBlockValue_nonneg r c k 2 (hc 2 le_rfl hn)
      _ ≤ family.sup' hfamily (vectorExtremalBlockValue r c k) :=
        Finset.le_sup' _ htwo
  · intro k hk hkn
    rw [vectorExtremalEnvelope, dif_pos hn,
      vectorExtremalEnvelope, dif_pos hn]
    rw [Finset.sup'_le_iff hfamily]
    intro j hjFamily
    have hj := Finset.mem_Icc.mp hjFamily
    calc
      vectorExtremalBlockValue r c k j ≤
          vectorExtremalBlockValue r c (k + 1) j :=
        vectorExtremalBlockValue_mono r c
          (hc j hj.1 hj.2) (by omega)
      _ ≤ family.sup' hfamily
          (vectorExtremalBlockValue r c (k + 1)) :=
        Finset.le_sup' _ hjFamily
  · intro k hrk hkn
    rw [vectorExtremalEnvelope, dif_pos hn,
      vectorExtremalEnvelope, dif_pos hn]
    obtain ⟨j, hjFamily, hjMaximum⟩ :=
      Finset.exists_mem_eq_sup' hfamily
        (vectorExtremalBlockValue r c (k + 1))
    have hj := Finset.mem_Icc.mp hjFamily
    rw [hjMaximum]
    calc
      vectorExtremalBlockValue r c (k + 1) j /
            (k.choose r : ℕ) ≤
          vectorExtremalBlockValue r c k j /
            ((k - 1).choose r : ℕ) :=
        vectorExtremalBlockValue_ratio_succ r c hr
          (hc j hj.1 hj.2) hrk
      _ ≤ family.sup' hfamily (vectorExtremalBlockValue r c k) /
            ((k - 1).choose r : ℕ) :=
        div_le_div_of_nonneg_right
          (Finset.le_sup' _ hjFamily) (by positivity)

/-- Realizabilidade ampliada por uma família finita de blocos vetoriais
extremais. -/
def IsVectorExtremalBlockRealizable
    (r n : ℕ) (q : ℕ → ℝ) : Prop :=
  1 ≤ r ∧ 2 ≤ n ∧ ∃ c : ℕ → ℝ,
    (∀ j, 2 ≤ j → j ≤ n → 0 ≤ c j) ∧
    ∀ k, 1 ≤ k → k ≤ n →
      q k = vectorExtremalEnvelope r c n k

/-- Caracterização necessária e suficiente dentro da classe ampliada de
blocos extremais: exatamente as sequências que satisfazem as condições
vetoriais admitem a construção inversa finita. -/
theorem vectorExtremalBlockRealizable_iff_expandedVectorProfile
    {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) (q : ℕ → ℝ) :
    IsVectorExtremalBlockRealizable r n q ↔
      IsExpandedVectorProfile r n q := by
  constructor
  · rintro ⟨_hr, _hn, c, hc, hq⟩
    have hprofile :=
      vectorExtremalEnvelope_isExpandedVectorProfile c hr hn hc
    rcases hprofile with ⟨hzero, hnonneg, hmono, hratio⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hq 1 (by omega) (by omega)]
      exact hzero
    · intro k hk hkn
      rw [hq k hk hkn]
      exact hnonneg k hk hkn
    · intro k l hk hkl hln
      rw [hq k hk (hkl.trans hln), hq l (hk.trans hkl) hln]
      exact hmono k l hk hkl hln
    · intro k l hrk hkl hln
      rw [hq l (by omega) hln,
        hq k (by omega) (hkl.trans hln)]
      exact hratio k l hrk hkl hln
  · intro hq
    refine ⟨hr, hn, q, ?_, ?_⟩
    · intro j hj hjn
      exact hq.2.1 j (by omega) hjn
    · intro k hk hkn
      exact (vectorExtremalEnvelope_eq_target hr hn hq hk hkn).symm

end PerfisMinimax
