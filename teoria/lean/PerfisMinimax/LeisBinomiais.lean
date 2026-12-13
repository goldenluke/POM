import PerfisMinimax.EstruturaEsparsa

namespace PerfisMinimax

/-!
Contagem exata de amostragem sem reposição e leis binomiais derivadas de
decomposições balanceadas esparsas.
-/

/-- Família dos subconjuntos de `ambient` com cardinal `k` que contêm
integralmente `fixed`. -/
def containingSubsets {ι : Type*} [DecidableEq ι]
    (ambient fixed : Finset ι) (k : ℕ) : Finset (Finset ι) :=
  (ambient.powersetCard k).filter fun candidate => fixed ⊆ candidate

/-- O número de subconjuntos de tamanho `k` que contêm um conjunto fixo de
tamanho `t` é `choose (l-t) (k-t)`. -/
theorem card_containingSubsets {ι : Type*} [DecidableEq ι]
    (ambient fixed : Finset ι) (k : ℕ)
    (hfixed : fixed ⊆ ambient) (hfixedk : fixed.card ≤ k) :
    (containingSubsets ambient fixed k).card =
      (ambient.card - fixed.card).choose (k - fixed.card) := by
  let source := (ambient \ fixed).powersetCard (k - fixed.card)
  have hsourceCard : source.card =
      (ambient.card - fixed.card).choose (k - fixed.card) := by
    dsimp [source]
    rw [Finset.card_powersetCard, Finset.card_sdiff hfixed]
  rw [← hsourceCard]
  symm
  apply Finset.card_bij'
      (fun candidate _ => fixed ∪ candidate)
      (fun candidate _ => candidate \ fixed)
  · intro candidate hcandidate
    have hc := Finset.mem_powersetCard.mp hcandidate
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powersetCard.mpr
      constructor
      · exact Finset.union_subset hfixed
          (hc.1.trans Finset.sdiff_subset)
      · rw [Finset.card_union_of_disjoint]
        · omega
        · exact (Finset.disjoint_sdiff
            (s := fixed) (t := ambient)).mono_right hc.1
    · exact Finset.subset_union_left
  · intro candidate hcandidate
    have hc := Finset.mem_filter.mp hcandidate
    have hpowerset := Finset.mem_powersetCard.mp hc.1
    apply Finset.mem_powersetCard.mpr
    constructor
    · exact Finset.sdiff_subset_sdiff hpowerset.1 (fun _ h => h)
    · rw [Finset.card_sdiff hc.2, hpowerset.2]
  · intro candidate hcandidate
    have hc := Finset.mem_powersetCard.mp hcandidate
    exact Finset.union_sdiff_cancel_left
      ((Finset.disjoint_sdiff
        (s := fixed) (t := ambient)).mono_right hc.1)
  · intro candidate hcandidate
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hcandidate).2

/-- Soma de uma contribuição constante sobre todos os subconjuntos de
tamanho `k` que contêm um suporte fixo. -/
theorem sum_if_subset_powersetCard {ι : Type*} [DecidableEq ι]
    (ambient fixed : Finset ι) (k : ℕ) (value : ℝ)
    (hfixed : fixed ⊆ ambient) (hfixedk : fixed.card ≤ k) :
    (∑ candidate ∈ ambient.powersetCard k,
        if fixed ⊆ candidate then value else 0) =
      ((ambient.card - fixed.card).choose
        (k - fixed.card) : ℕ) * value := by
  classical
  rw [← Finset.sum_filter]
  change (∑ _candidate ∈ containingSubsets ambient fixed k, value) = _
  rw [Finset.sum_const, nsmul_eq_mul,
    card_containingSubsets ambient fixed k hfixed hfixedk]

/-- Identidade exata da massa total de um prior quando se somam todos os
subconjuntos de cardinal `k`: cada índice aparece em exatamente
`choose (l-1) (k-1)` subconjuntos. -/
theorem sum_subsetMass_powersetCard {ι : Type*} [DecidableEq ι]
    (ambient : Finset ι) (k : ℕ) (weight : ι → ℝ) (hk : 1 ≤ k) :
    (∑ candidate ∈ ambient.powersetCard k,
        ∑ i ∈ candidate, weight i) =
      ((ambient.card - 1).choose (k - 1) : ℕ) *
        ∑ i ∈ ambient, weight i := by
  classical
  have hrewrite : ∀ candidate ∈ ambient.powersetCard k,
      (∑ i ∈ candidate, weight i) =
        ∑ i ∈ ambient, if i ∈ candidate then weight i else 0 := by
    intro candidate hcandidate
    have hsubset := (Finset.mem_powersetCard.mp hcandidate).1
    have hfilter :
        ambient.filter (fun i => i ∈ candidate) = candidate := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · exact fun hi => hi.2
      · intro hi
        exact ⟨hsubset hi, hi⟩
    calc
      (∑ i ∈ candidate, weight i) =
          ∑ i ∈ ambient.filter (fun i => i ∈ candidate), weight i := by
        rw [hfilter]
      _ = ∑ i ∈ ambient,
          if i ∈ candidate then weight i else 0 := by
        rw [Finset.sum_filter]
  calc
    (∑ candidate ∈ ambient.powersetCard k,
        ∑ i ∈ candidate, weight i) =
        ∑ candidate ∈ ambient.powersetCard k,
          ∑ i ∈ ambient,
            if i ∈ candidate then weight i else 0 := by
      apply Finset.sum_congr rfl
      intro candidate hcandidate
      exact hrewrite candidate hcandidate
    _ = ∑ i ∈ ambient,
          ∑ candidate ∈ ambient.powersetCard k,
            if i ∈ candidate then weight i else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ i ∈ ambient,
          ((ambient.card - 1).choose (k - 1) : ℕ) * weight i := by
      apply Finset.sum_congr rfl
      intro i hi
      simpa using sum_if_subset_powersetCard
        ambient ({i} : Finset ι) k (weight i)
        (by simpa using hi) (by simpa using hk)
    _ = ((ambient.card - 1).choose (k - 1) : ℕ) *
          ∑ i ∈ ambient, weight i := by
      rw [Finset.mul_sum]

/-- Contagem exata das contribuições que sobrevivem à restrição a todos
os subconjuntos de cardinal `k`. -/
theorem sum_survivingComponents_powersetCard
    {ι α : Type*} [DecidableEq ι] [Fintype α]
    (ambient : Finset ι) (k : ℕ)
    (support : α → Finset ι) (contribution : α → ℝ)
    (hsupport : ∀ a, support a ⊆ ambient)
    (hcard : ∀ a, (support a).card ≤ k) :
    (∑ candidate ∈ ambient.powersetCard k,
        ∑ a, if support a ⊆ candidate then contribution a else 0) =
      ∑ a, ((ambient.card - (support a).card).choose
        (k - (support a).card) : ℕ) * contribution a := by
  classical
  calc
    (∑ candidate ∈ ambient.powersetCard k,
        ∑ a, if support a ⊆ candidate then contribution a else 0) =
        ∑ a, ∑ candidate ∈ ambient.powersetCard k,
          if support a ⊆ candidate then contribution a else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ a, ((ambient.card - (support a).card).choose
        (k - (support a).card) : ℕ) * contribution a := by
      apply Finset.sum_congr rfl
      intro a ha
      exact sum_if_subset_powersetCard
        ambient (support a) k (contribution a)
        (hsupport a) (hcard a)

/-- Identidade cruzada que converte as contagens de sobrevivência de pares
no coeficiente `(k-1)/(l-1)`. -/
theorem pair_choose_cross_identity (l k : ℕ) (hk : 2 ≤ k) (hkl : k ≤ l) :
    (l - 1) * (l - 2).choose (k - 2) =
      (k - 1) * (l - 1).choose (k - 1) := by
  have h := Nat.succ_mul_choose_eq (l - 2) (k - 2)
  have hl : 2 ≤ l := hk.trans hkl
  simpa only [Nat.succ_eq_add_one,
    show l - 2 + 1 = l - 1 by omega,
    show k - 2 + 1 = k - 1 by omega,
    Nat.mul_comm] using h

/-- Identidade geral entre a contagem de sobrevivência de um suporte de
tamanho `t` e a razão binomial normalizada das ordens `k` e `l`. -/
theorem support_choose_cross_identity (l k t : ℕ)
    (ht : 1 ≤ t) (htk : t ≤ k) (hkl : k ≤ l) :
    (l - 1).choose (t - 1) * (l - t).choose (k - t) =
      (k - 1).choose (t - 1) * (l - 1).choose (k - 1) := by
  have h := Nat.choose_mul
    (n := l - 1) (k := k - 1) (s := t - 1)
    (by omega) (by omega)
  have hlsub : (l - 1) - (t - 1) = l - t := by omega
  have hksub : (k - 1) - (t - 1) = k - t := by omega
  rw [hlsub, hksub] at h
  nlinarith [h]

/-- Lei binomial exata para componentes cujo suporte tem cardinal fixo
`t`. O caso `t = r + 1` produz
`choose (k-1) r / choose (l-1) r`, a constante vetorial do manuscrito. -/
theorem fixed_support_decomposition_order_law
    {ι α : Type*} [DecidableEq ι] [Fintype α]
    (ambient : Finset ι) (k t : ℕ)
    (prior : ι → ℝ) (support : α → Finset ι)
    (contribution : α → ℝ) (small large : ℝ)
    (ht : 1 ≤ t) (htk : t ≤ k) (hkl : k ≤ ambient.card)
    (hpriorSum : (∑ i ∈ ambient, prior i) = 1)
    (hsupport : ∀ a, support a ⊆ ambient)
    (hsupportCard : ∀ a, (support a).card = t)
    (hlarge : (∑ a, contribution a) = large)
    (hrestriction : ∀ candidate ∈ ambient.powersetCard k,
      (∑ a, if support a ⊆ candidate then contribution a else 0) ≤
        (∑ i ∈ candidate, prior i) * small) :
    (((k - 1).choose (t - 1) : ℕ) /
      ((ambient.card - 1).choose (t - 1) : ℕ)) * large ≤ small := by
  classical
  let survivalCount : ℝ :=
    ((ambient.card - t).choose (k - t) : ℕ)
  let pointCount : ℝ :=
    ((ambient.card - 1).choose (k - 1) : ℕ)
  let supportNumerator : ℝ := ((k - 1).choose (t - 1) : ℕ)
  let supportDenominator : ℝ :=
    ((ambient.card - 1).choose (t - 1) : ℕ)
  have hk : 1 ≤ k := ht.trans htk
  have hcardForComponents : ∀ a, (support a).card ≤ k := by
    intro a
    rw [hsupportCard a]
    exact htk
  have hsumInequality :
      (∑ candidate ∈ ambient.powersetCard k,
          ∑ a, if support a ⊆ candidate then contribution a else 0) ≤
        ∑ candidate ∈ ambient.powersetCard k,
          (∑ i ∈ candidate, prior i) * small :=
    Finset.sum_le_sum hrestriction
  have hsurvival :
      (∑ candidate ∈ ambient.powersetCard k,
          ∑ a, if support a ⊆ candidate then contribution a else 0) =
        survivalCount * large := by
    rw [sum_survivingComponents_powersetCard
      ambient k support contribution hsupport hcardForComponents]
    simp_rw [hsupportCard]
    dsimp [survivalCount]
    rw [← Finset.mul_sum, hlarge]
  have hmass :
      (∑ candidate ∈ ambient.powersetCard k,
          (∑ i ∈ candidate, prior i) * small) =
        pointCount * small := by
    calc
      (∑ candidate ∈ ambient.powersetCard k,
          (∑ i ∈ candidate, prior i) * small) =
          (∑ candidate ∈ ambient.powersetCard k,
            ∑ i ∈ candidate, prior i) * small := by
        rw [Finset.sum_mul]
      _ = (((ambient.card - 1).choose (k - 1) : ℕ) *
          ∑ i ∈ ambient, prior i) * small := by
        rw [sum_subsetMass_powersetCard ambient k prior hk]
      _ = pointCount * small := by
        rw [hpriorSum]
        simp [pointCount]
  have hcount : survivalCount * large ≤ pointCount * small := by
    rw [← hsurvival, ← hmass]
    exact hsumInequality
  have hpointCountPositive : 0 < pointCount := by
    dsimp [pointCount]
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ ambient.card - 1)
  have hsupportDenominatorPositive : 0 < supportDenominator := by
    dsimp [supportDenominator]
    exact_mod_cast Nat.choose_pos
      (by omega : t - 1 ≤ ambient.card - 1)
  have hcrossNat := support_choose_cross_identity
    ambient.card k t ht htk hkl
  have hcross : supportDenominator * survivalCount =
      supportNumerator * pointCount := by
    dsimp [supportDenominator, survivalCount,
      supportNumerator, pointCount]
    exact_mod_cast hcrossNat
  have hcoefficient : supportNumerator / supportDenominator =
      survivalCount / pointCount := by
    apply (div_eq_div_iff
      (ne_of_gt hsupportDenominatorPositive)
      (ne_of_gt hpointCountPositive)).2
    nlinarith [hcross]
  change (supportNumerator / supportDenominator) * large ≤ small
  rw [hcoefficient]
  calc
    survivalCount / pointCount * large =
        (survivalCount * large) / pointCount := by ring
    _ ≤ small := (div_le_iff₀ hpointCountPositive).2 (by
      nlinarith [hcount])

/-- Lei binomial para decomposições cujas componentes podem ter suportes de
cardinalidades diferentes, todos limitados por `t`. Cada suporte é ampliado,
sem alterar sua contribuição, até um suporte de cardinal exatamente `t`.
Reter somente essas cópias ampliadas fornece uma cota inferior válida; logo a
constante de pior caso é a correspondente à dimensão máxima `t - 1`.

Este é o passo combinatório que transforma a decomposição geométrica de
Carathéodory, cujos suportes têm cardinal no máximo `finrank + 1`, na lei
binomial universal do perfil. -/
theorem bounded_support_decomposition_order_law
    {ι α : Type*} [DecidableEq ι] [Fintype α]
    (ambient : Finset ι) (k t : ℕ)
    (prior : ι → ℝ) (support : α → Finset ι)
    (contribution : α → ℝ) (small large : ℝ)
    (ht : 1 ≤ t) (htk : t ≤ k) (hkl : k ≤ ambient.card)
    (hpriorSum : (∑ i ∈ ambient, prior i) = 1)
    (hsupport : ∀ a, support a ⊆ ambient)
    (hsupportCard : ∀ a, (support a).card ≤ t)
    (hcontribution : ∀ a, 0 ≤ contribution a)
    (hlarge : (∑ a, contribution a) = large)
    (hrestriction : ∀ candidate ∈ ambient.powersetCard k,
      (∑ a, if support a ⊆ candidate then contribution a else 0) ≤
        (∑ i ∈ candidate, prior i) * small) :
    (((k - 1).choose (t - 1) : ℕ) /
      ((ambient.card - 1).choose (t - 1) : ℕ)) * large ≤ small := by
  classical
  have htAmbient : t ≤ ambient.card := htk.trans hkl
  have hexpand : ∀ a : α, ∃ padded : Finset ι,
      support a ⊆ padded ∧ padded ⊆ ambient ∧ padded.card = t := by
    intro a
    obtain ⟨padded, hsmall, hlargeAmbient, hcard⟩ :=
      Finset.exists_subsuperset_card_eq
        (hsupport a) (hsupportCard a) htAmbient
    exact ⟨padded, hsmall, hlargeAmbient, hcard⟩
  choose padded hpaddedSupport hpaddedAmbient hpaddedCard using hexpand
  apply fixed_support_decomposition_order_law
      ambient k t prior padded contribution small large
      ht htk hkl hpriorSum hpaddedAmbient hpaddedCard hlarge
  intro candidate hcandidate
  calc
    (∑ a, if padded a ⊆ candidate then contribution a else 0) ≤
        ∑ a, if support a ⊆ candidate then contribution a else 0 := by
      apply Finset.sum_le_sum
      intro a ha
      by_cases hpadded : padded a ⊆ candidate
      · have horiginal : support a ⊆ candidate :=
          (hpaddedSupport a).trans hpadded
        simp [hpadded, horiginal]
      · simp only [hpadded, if_false]
        split_ifs
        · exact hcontribution a
        · exact le_rfl
    _ ≤ (∑ i ∈ candidate, prior i) * small :=
      hrestriction candidate hcandidate

/-- Lei universal escalar na forma abstrata exata usada pelo POM. Uma
decomposição em contribuições pareadas, combinada com as desigualdades de
restrição para cada subfamília de tamanho `k`, implica o fator ótimo
`(k-1)/(l-1)`. Todas as contagens de amostragem são demonstradas, não
assumidas. -/
theorem paired_decomposition_order_law
    {ι α : Type*} [DecidableEq ι] [Fintype α]
    (ambient : Finset ι) (k : ℕ)
    (prior : ι → ℝ) (support : α → Finset ι)
    (contribution : α → ℝ) (small large : ℝ)
    (hk : 2 ≤ k) (hkl : k ≤ ambient.card)
    (hpriorSum : (∑ i ∈ ambient, prior i) = 1)
    (hsupport : ∀ a, support a ⊆ ambient)
    (hsupportPair : ∀ a, (support a).card = 2)
    (hlarge : (∑ a, contribution a) = large)
    (hrestriction : ∀ candidate ∈ ambient.powersetCard k,
      (∑ a, if support a ⊆ candidate then contribution a else 0) ≤
        (∑ i ∈ candidate, prior i) * small) :
    (((k : ℝ) - 1) / ((ambient.card : ℝ) - 1)) * large ≤ small := by
  classical
  let pairCount : ℝ :=
    ((ambient.card - 2).choose (k - 2) : ℕ)
  let pointCount : ℝ :=
    ((ambient.card - 1).choose (k - 1) : ℕ)
  have hcardForComponents : ∀ a, (support a).card ≤ k := by
    intro a
    rw [hsupportPair a]
    exact hk
  have hsumInequality :
      (∑ candidate ∈ ambient.powersetCard k,
          ∑ a, if support a ⊆ candidate then contribution a else 0) ≤
        ∑ candidate ∈ ambient.powersetCard k,
          (∑ i ∈ candidate, prior i) * small := by
    exact Finset.sum_le_sum hrestriction
  have hsurvival :
      (∑ candidate ∈ ambient.powersetCard k,
          ∑ a, if support a ⊆ candidate then contribution a else 0) =
        pairCount * large := by
    rw [sum_survivingComponents_powersetCard
      ambient k support contribution hsupport hcardForComponents]
    simp_rw [hsupportPair]
    dsimp [pairCount]
    rw [← Finset.mul_sum, hlarge]
  have hmass :
      (∑ candidate ∈ ambient.powersetCard k,
          (∑ i ∈ candidate, prior i) * small) =
        pointCount * small := by
    calc
      (∑ candidate ∈ ambient.powersetCard k,
          (∑ i ∈ candidate, prior i) * small) =
          (∑ candidate ∈ ambient.powersetCard k,
            ∑ i ∈ candidate, prior i) * small := by
        rw [Finset.sum_mul]
      _ = (((ambient.card - 1).choose (k - 1) : ℕ) *
          ∑ i ∈ ambient, prior i) * small := by
        rw [sum_subsetMass_powersetCard ambient k prior (by omega)]
      _ = pointCount * small := by
        rw [hpriorSum]
        simp [pointCount]
  have hcount : pairCount * large ≤ pointCount * small := by
    rw [← hsurvival, ← hmass]
    exact hsumInequality
  have hpointCountPositive : 0 < pointCount := by
    dsimp [pointCount]
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ ambient.card - 1)
  have hambientDenominator : 0 < (ambient.card : ℝ) - 1 := by
    have hambientReal : (2 : ℝ) ≤ ambient.card := by
      exact_mod_cast (show 2 ≤ ambient.card by omega)
    linarith
  have hcrossNat := pair_choose_cross_identity
    ambient.card k hk hkl
  have hcross :
      ((ambient.card : ℝ) - 1) * pairCount =
        ((k : ℝ) - 1) * pointCount := by
    have hcrossCast := congrArg (fun n : ℕ => (n : ℝ)) hcrossNat
    norm_num only [Nat.cast_mul] at hcrossCast
    rw [Nat.cast_sub (by omega : 1 ≤ ambient.card),
      Nat.cast_sub (by omega : 1 ≤ k)] at hcrossCast
    simpa [pairCount, pointCount] using hcrossCast
  have hcoefficient :
      ((k : ℝ) - 1) / ((ambient.card : ℝ) - 1) =
        pairCount / pointCount := by
    apply (div_eq_div_iff
      (ne_of_gt hambientDenominator)
      (ne_of_gt hpointCountPositive)).2
    nlinarith [hcross]
  rw [hcoefficient]
  calc
    pairCount / pointCount * large =
        (pairCount * large) / pointCount := by ring
    _ ≤ small := (div_le_iff₀ hpointCountPositive).2 (by
      nlinarith [hcount])

end PerfisMinimax
