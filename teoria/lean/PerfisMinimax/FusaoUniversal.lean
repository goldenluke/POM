import PerfisMinimax.Extensoes

namespace PerfisMinimax

/-!
Necessidade da fusão proporcional no núcleo binário.

Para quatro massas estritamente positivas, a soma dos dois mínimos separados
coincide com o mínimo da coluna fundida para toda razão de prior positiva se,
e somente se, os vetores bidimensionais têm produto cruzado nulo. A aplicação
simultânea a todos os pares de históricos caracteriza colunas estritamente
positivas proporcionais.
-/

/-- Identidade escalar da fusão de duas colunas para uma razão de prior
positiva. -/
def BinaryFusionIdentity (a b c d t : ℝ) : Prop :=
  min (t * a) b + min (t * c) d =
    min (t * (a + c)) (b + d)

/-- Se os dois vetores de pesos têm produto cruzado nulo, a fusão preserva
o mínimo binário para toda razão de prior. -/
theorem binaryFusionIdentity_of_cross
    (a b c d t : ℝ)
    (ha : 0 < a) (_hb : 0 < b) (hc : 0 < c) (_hd : 0 < d)
    (hcross : a * d = b * c) :
    BinaryFusionIdentity a b c d t := by
  unfold BinaryFusionIdentity
  by_cases hab : t * a ≤ b
  · have hac := mul_le_mul_of_nonneg_right hab (le_of_lt hc)
    have htcd : t * c ≤ d := by
      have hapos : 0 < a := ha
      nlinarith [hac]
    rw [min_eq_left hab, min_eq_left htcd]
    rw [min_eq_left (by linarith)]
    ring
  · have hba : b ≤ t * a := le_of_not_ge hab
    have hbac := mul_le_mul_of_nonneg_right hba (le_of_lt hc)
    have hdtc : d ≤ t * c := by
      have hapos : 0 < a := ha
      nlinarith [hbac]
    rw [min_eq_right hba, min_eq_right hdtc]
    rw [min_eq_right (by linarith)]

/-- Preservar a identidade para toda razão positiva força o produto cruzado
nulo. O ponto de teste é a razão em que a coluna fundida troca de ramo. -/
theorem cross_of_binaryFusionIdentity_all
    (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hfusion : ∀ t, 0 < t → BinaryFusionIdentity a b c d t) :
    a * d = b * c := by
  let t := (b + d) / (a + c)
  have hden : 0 < a + c := add_pos ha hc
  have hnum : 0 < b + d := add_pos hb hd
  have ht : 0 < t := div_pos hnum hden
  have htcombined : t * (a + c) = b + d := by
    dsimp [t]
    exact div_mul_cancel₀ (b + d) (ne_of_gt hden)
  have hid := hfusion t ht
  unfold BinaryFusionIdentity at hid
  rw [htcombined, min_self] at hid
  have hfirstLe : min (t * a) b ≤ b := min_le_right _ _
  have hsecondLe : min (t * c) d ≤ d := min_le_right _ _
  have hfirstEq : min (t * a) b = b := by linarith
  have hsecondEq : min (t * c) d = d := by linarith
  have hbta : b ≤ t * a := by
    by_contra hnot
    have hlt : t * a < b := lt_of_not_ge hnot
    rw [min_eq_left (le_of_lt hlt)] at hfirstEq
    linarith
  have hdtc : d ≤ t * c := by
    by_contra hnot
    have hlt : t * c < d := lt_of_not_ge hnot
    rw [min_eq_left (le_of_lt hlt)] at hsecondEq
    linarith
  have hbfrac : b ≤ ((b + d) * a) / (a + c) := by
    calc
      b ≤ t * a := hbta
      _ = ((b + d) * a) / (a + c) := by
        dsimp [t]
        ring
  have hdfrac : d ≤ ((b + d) * c) / (a + c) := by
    calc
      d ≤ t * c := hdtc
      _ = ((b + d) * c) / (a + c) := by
        dsimp [t]
        ring
  have hbc_le_ad : b * c ≤ a * d := by
    have hmul := (le_div_iff₀ hden).1 hbfrac
    nlinarith
  have had_le_bc : a * d ≤ b * c := by
    have hmul := (le_div_iff₀ hden).1 hdfrac
    nlinarith
  exact le_antisymm had_le_bc hbc_le_ad

/-- Caracterização escalar necessária e suficiente da preservação binária
universal. -/
theorem binaryFusionIdentity_all_iff_cross
    (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∀ t, 0 < t → BinaryFusionIdentity a b c d t) ↔
      a * d = b * c := by
  constructor
  · exact cross_of_binaryFusionIdentity_all a b c d ha hb hc hd
  · intro hcross t _ht
    exact binaryFusionIdentity_of_cross
      a b c d t ha hb hc hd hcross

/-- A necessidade escalar continua válida na fronteira do ortante: zeros
podem aparecer, mas a identidade universal ainda equivale ao produto cruzado
nulo. -/
theorem binaryFusionIdentity_all_iff_cross_nonnegative
    (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (∀ t, 0 < t → BinaryFusionIdentity a b c d t) ↔
      a * d = b * c := by
  constructor
  · intro hfusion
    by_cases hdenzero : a + c = 0
    · have ha0 : a = 0 := by linarith
      have hc0 : c = 0 := by linarith
      simp [ha0, hc0]
    · by_cases hnumzero : b + d = 0
      · have hb0 : b = 0 := by linarith
        have hd0 : d = 0 := by linarith
        simp [hb0, hd0]
      · have hden : 0 < a + c := lt_of_le_of_ne (add_nonneg ha hc)
          (Ne.symm hdenzero)
        have hnum : 0 < b + d := lt_of_le_of_ne (add_nonneg hb hd)
          (Ne.symm hnumzero)
        let t := (b + d) / (a + c)
        have ht : 0 < t := div_pos hnum hden
        have htcombined : t * (a + c) = b + d := by
          dsimp [t]
          exact div_mul_cancel₀ (b + d) (ne_of_gt hden)
        have hid := hfusion t ht
        unfold BinaryFusionIdentity at hid
        rw [htcombined, min_self] at hid
        have hfirstLe : min (t * a) b ≤ b := min_le_right _ _
        have hsecondLe : min (t * c) d ≤ d := min_le_right _ _
        have hfirstEq : min (t * a) b = b := by linarith
        have hsecondEq : min (t * c) d = d := by linarith
        have hbta : b ≤ t * a := by
          by_contra hnot
          have hlt : t * a < b := lt_of_not_ge hnot
          rw [min_eq_left (le_of_lt hlt)] at hfirstEq
          linarith
        have hdtc : d ≤ t * c := by
          by_contra hnot
          have hlt : t * c < d := lt_of_not_ge hnot
          rw [min_eq_left (le_of_lt hlt)] at hsecondEq
          linarith
        have hbfrac : b ≤ ((b + d) * a) / (a + c) := by
          calc
            b ≤ t * a := hbta
            _ = ((b + d) * a) / (a + c) := by
              dsimp [t]
              ring
        have hdfrac : d ≤ ((b + d) * c) / (a + c) := by
          calc
            d ≤ t * c := hdtc
            _ = ((b + d) * c) / (a + c) := by
              dsimp [t]
              ring
        have hbc_le_ad : b * c ≤ a * d := by
          have hmul := (le_div_iff₀ hden).1 hbfrac
          nlinarith
        have had_le_bc : a * d ≤ b * c := by
          have hmul := (le_div_iff₀ hden).1 hdfrac
          nlinarith
        exact le_antisymm had_le_bc hbc_le_ad
  · intro hcross t _ht
    unfold BinaryFusionIdentity
    by_cases ha0 : a = 0
    · by_cases hc0 : c = 0
      · simp [ha0, hc0, min_eq_left hb, min_eq_left hd,
          add_nonneg hb hd]
      · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        have hb0 : b = 0 := by nlinarith
        simp [ha0, hb0]
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      by_cases hab : t * a ≤ b
      · have hac := mul_le_mul_of_nonneg_right hab hc
        have htcd : t * c ≤ d := by nlinarith [hac]
        rw [min_eq_left hab, min_eq_left htcd]
        rw [min_eq_left (by linarith)]
        ring
      · have hba : b ≤ t * a := le_of_not_ge hab
        have hbac := mul_le_mul_of_nonneg_right hba hc
        have hdtc : d ≤ t * c := by nlinarith [hbac]
        rw [min_eq_right hba, min_eq_right hdtc]
        rw [min_eq_right (by linarith)]

/-- A fusão preserva todos os problemas binários induzidos pelas duas
colunas. -/
def PreservesEveryBinaryFusion {ι : Type*}
    (first second : ι → ℝ) : Prop :=
  ∀ i j t, 0 < t →
    BinaryFusionIdentity
      (first i) (first j) (second i) (second j) t

/-- No interior estrito do ortante positivo, preservar todas as perdas Bayes
binárias caracteriza exatamente a proporcionalidade positiva das colunas. -/
theorem preservesEveryBinaryFusion_iff_positiveProportional
    {ι : Type*} [Nonempty ι]
    (first second : ι → ℝ)
    (hfirst : ∀ i, 0 < first i)
    (hsecond : ∀ i, 0 < second i) :
    PreservesEveryBinaryFusion first second ↔
      ∃ α : ℝ, 0 < α ∧ ∀ i, second i = α * first i := by
  constructor
  · intro hpreserves
    let base : ι := Classical.choice inferInstance
    let α : ℝ := second base / first base
    have hα : 0 < α := div_pos (hsecond base) (hfirst base)
    refine ⟨α, hα, ?_⟩
    intro i
    have hcross :
        first base * second i = first i * second base :=
      (binaryFusionIdentity_all_iff_cross
        (first base) (first i) (second base) (second i)
        (hfirst base) (hfirst i) (hsecond base) (hsecond i)).1
        (fun t ht => hpreserves base i t ht)
    dsimp [α]
    field_simp [ne_of_gt (hfirst base)]
    nlinarith
  · rintro ⟨α, hα, hproportional⟩
    intro i j t ht
    apply binaryFusionIdentity_of_cross
      (first i) (first j) (second i) (second j) t
      (hfirst i) (hfirst j) (hsecond i) (hsecond j)
    rw [hproportional i, hproportional j]
    ring

/-- Caracterização universal com zeros permitidos. A hipótese de que ambas
as colunas são não nulas exclui a proporcionalidade degenerada por fator
zero. -/
theorem preservesEveryBinaryFusion_iff_positiveProportional_nonnegative
    {ι : Type*}
    (first second : ι → ℝ)
    (hfirst : ∀ i, 0 ≤ first i)
    (hsecond : ∀ i, 0 ≤ second i)
    (hfirstNonzero : ∃ i, 0 < first i)
    (hsecondNonzero : ∃ i, 0 < second i) :
    PreservesEveryBinaryFusion first second ↔
      ∃ α : ℝ, 0 < α ∧ ∀ i, second i = α * first i := by
  constructor
  · intro hpreserves
    obtain ⟨base, hbaseFirst⟩ := hfirstNonzero
    obtain ⟨witness, hwitnessSecond⟩ := hsecondNonzero
    have hbaseCross :
        first base * second witness =
          first witness * second base :=
      (binaryFusionIdentity_all_iff_cross_nonnegative
        (first base) (first witness) (second base) (second witness)
        (hfirst base) (hfirst witness) (hsecond base)
        (hsecond witness)).1
        (fun t ht => hpreserves base witness t ht)
    have hbaseSecond : 0 < second base := by
      have hnonnegative := hsecond base
      by_contra hnot
      have hzero : second base = 0 := le_antisymm (le_of_not_gt hnot)
        hnonnegative
      rw [hzero] at hbaseCross
      nlinarith
    let α : ℝ := second base / first base
    have hα : 0 < α := div_pos hbaseSecond hbaseFirst
    refine ⟨α, hα, ?_⟩
    intro i
    have hcross :
        first base * second i = first i * second base :=
      (binaryFusionIdentity_all_iff_cross_nonnegative
        (first base) (first i) (second base) (second i)
        (hfirst base) (hfirst i) (hsecond base) (hsecond i)).1
        (fun t ht => hpreserves base i t ht)
    dsimp [α]
    field_simp [ne_of_gt hbaseFirst]
    nlinarith
  · rintro ⟨α, hα, hproportional⟩
    intro i j t ht
    have hcross :
        first i * second j = first j * second i := by
      rw [hproportional i, hproportional j]
      ring
    exact ((binaryFusionIdentity_all_iff_cross_nonnegative
      (first i) (first j) (second i) (second j)
      (hfirst i) (hfirst j) (hsecond i) (hsecond j)).2 hcross) t ht

/-- Preservação binária exigida apenas entre históricos de alvos distintos;
pares com o mesmo alvo não impõem restrição de ambiguidade. -/
def PreservesTargetSeparatedBinaryFusion {ι τ : Type*}
    (target : ι → τ) (first second : ι → ℝ) : Prop :=
  ∀ i j, target i ≠ target j → ∀ t, 0 < t →
    BinaryFusionIdentity
      (first i) (first j) (second i) (second j) t

/-- Uma coluna é suportada numa única classe de alvo. -/
def ColumnSupportedOnTarget {ι τ : Type*}
    (weight : ι → ℝ) (target : ι → τ) (value : τ) : Prop :=
  ∀ i, weight i ≠ 0 → target i = value

/-- Uma identidade cruzada pode ser propagada por um histórico intermediário
de massa positiva na primeira coluna. -/
theorem cross_relation_trans
    (a b c x y z : ℝ) (hb : b ≠ 0)
    (hab : a * y = b * x) (hbc : b * z = c * y) :
    a * z = c * x := by
  have hzero : b * (a * z - c * x) = 0 := by
    calc
      b * (a * z - c * x) =
          a * (b * z) - c * (b * x) := by ring
      _ = a * (c * y) - c * (a * y) := by rw [hbc, ← hab]
      _ = 0 := by ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hb)

/-- Caracterização completa da fusão que preserva todos os valores Bayes
binários relevantes para alvos fixados. Para colunas não negativas e não
nulas, as únicas possibilidades são proporcionalidade positiva ou ausência
de ambiguidade de ambas na mesma classe de alvo. -/
theorem targetSeparatedFusion_iff_proportional_or_sameTarget
    {ι τ : Type*}
    (target : ι → τ) (first second : ι → ℝ)
    (hfirst : ∀ i, 0 ≤ first i)
    (hsecond : ∀ i, 0 ≤ second i)
    (hfirstNonzero : ∃ i, 0 < first i)
    (hsecondNonzero : ∃ i, 0 < second i) :
    PreservesTargetSeparatedBinaryFusion target first second ↔
      (∃ α : ℝ, 0 < α ∧ ∀ i, second i = α * first i) ∨
      ∃ value : τ,
        ColumnSupportedOnTarget first target value ∧
        ColumnSupportedOnTarget second target value := by
  classical
  constructor
  · intro hpreserves
    by_cases hambiguous :
        ∃ p q, target p ≠ target q ∧
          0 < first p ∧ 0 < first q
    · rcases hambiguous with ⟨p, q, hpqTarget, hpFirst, hqFirst⟩
      have hcross (i j : ι) (htarget : target i ≠ target j) :
          first i * second j = first j * second i :=
        (binaryFusionIdentity_all_iff_cross_nonnegative
          (first i) (first j) (second i) (second j)
          (hfirst i) (hfirst j) (hsecond i) (hsecond j)).1
          (hpreserves i j htarget)
      obtain ⟨w, hwSecond⟩ := hsecondNonzero
      have hpSecond : 0 < second p := by
        by_cases hwp : target w = target p
        · have hwq : target w ≠ target q := by
            intro hwqEq
            exact hpqTarget (hwp.symm.trans hwqEq)
          have hqw := hcross q w (fun hqw => hwq hqw.symm)
          have hqSecond : 0 < second q := by
            have hnonneg := hsecond q
            by_contra hnot
            have hzero : second q = 0 :=
              le_antisymm (le_of_not_gt hnot) hnonneg
            rw [hzero] at hqw
            nlinarith [hfirst w]
          have hpq := hcross p q hpqTarget
          have hnonneg := hsecond p
          by_contra hnot
          have hzero : second p = 0 :=
            le_antisymm (le_of_not_gt hnot) hnonneg
          rw [hzero] at hpq
          nlinarith
        · have hpw := hcross p w (fun hpw => hwp hpw.symm)
          have hnonneg := hsecond p
          by_contra hnot
          have hzero : second p = 0 :=
            le_antisymm (le_of_not_gt hnot) hnonneg
          rw [hzero] at hpw
          nlinarith [hfirst w]
      let α : ℝ := second p / first p
      have hα : 0 < α := div_pos hpSecond hpFirst
      left
      refine ⟨α, hα, ?_⟩
      intro i
      have hpi : first p * second i = first i * second p := by
        by_cases hip : target i = target p
        · have hqiTarget : target q ≠ target i := by
            intro hqi
            exact hpqTarget (hip.symm.trans hqi.symm)
          have hpq := hcross p q hpqTarget
          have hqi := hcross q i hqiTarget
          exact cross_relation_trans
            (first p) (first q) (first i)
            (second p) (second q) (second i)
            (ne_of_gt hqFirst) hpq hqi
        · exact hcross p i (fun hpi => hip hpi.symm)
      dsimp [α]
      field_simp [ne_of_gt hpFirst]
      nlinarith
    · obtain ⟨base, hbaseFirst⟩ := hfirstNonzero
      right
      refine ⟨target base, ?_, ?_⟩
      · intro i hi
        have hiFirst : 0 < first i :=
          lt_of_le_of_ne (hfirst i) (Ne.symm hi)
        by_contra htarget
        exact hambiguous
          ⟨base, i, (fun h => htarget h.symm), hbaseFirst, hiFirst⟩
      · intro i hi
        have hiSecond : 0 < second i :=
          lt_of_le_of_ne (hsecond i) (Ne.symm hi)
        by_contra htarget
        have hcross : first base * second i = first i * second base :=
          (binaryFusionIdentity_all_iff_cross_nonnegative
            (first base) (first i) (second base) (second i)
            (hfirst base) (hfirst i) (hsecond base) (hsecond i)).1
            (hpreserves base i (fun h => htarget h.symm))
        have hfirstZero : first i = 0 := by
          by_contra hfirstNe
          have hiFirst : 0 < first i :=
            lt_of_le_of_ne (hfirst i) (Ne.symm hfirstNe)
          exact hambiguous
            ⟨base, i, (fun h => htarget h.symm), hbaseFirst, hiFirst⟩
        rw [hfirstZero] at hcross
        nlinarith
  · intro hclassification
    intro i j hijTarget t ht
    rcases hclassification with hproportional | htargetClass
    · rcases hproportional with ⟨α, hα, hproportional⟩
      have hcross : first i * second j = first j * second i := by
        rw [hproportional i, hproportional j]
        ring
      exact ((binaryFusionIdentity_all_iff_cross_nonnegative
        (first i) (first j) (second i) (second j)
        (hfirst i) (hfirst j) (hsecond i) (hsecond j)).2 hcross) t ht
    · rcases htargetClass with ⟨value, hfirstTarget, hsecondTarget⟩
      have hcross : first i * second j = first j * second i := by
        by_cases hiTarget : target i = value
        · have hjTarget : target j ≠ value := by
            intro hj
            exact hijTarget (hiTarget.trans hj.symm)
          have hfirstJ : first j = 0 := by
            by_contra hne
            exact hjTarget (hfirstTarget j hne)
          have hsecondJ : second j = 0 := by
            by_contra hne
            exact hjTarget (hsecondTarget j hne)
          simp [hfirstJ, hsecondJ]
        · have hfirstI : first i = 0 := by
            by_contra hne
            exact hiTarget (hfirstTarget i hne)
          have hsecondI : second i = 0 := by
            by_contra hne
            exact hiTarget (hsecondTarget i hne)
          simp [hfirstI, hsecondI]
      exact ((binaryFusionIdentity_all_iff_cross_nonnegative
        (first i) (first j) (second i) (second j)
        (hfirst i) (hfirst j) (hsecond i) (hsecond j)).2 hcross) t ht

end PerfisMinimax
