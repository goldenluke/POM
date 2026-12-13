import PerfisMinimax.GrafosPonderados

namespace PerfisMinimax

/-!
Caracterização numérica dos perfis ampliados e construção inversa por
blocos extremais. A formulação separa duas camadas: as desigualdades
intrínsecas do perfil e a envoltória produzida pelos blocos.
-/

/-- Axiomas locais de um perfil ampliado até a ordem `n`: nulidade em
ordem um, não negatividade, monotonicidade e decréscimo das razões
`q k / (k-1)`. -/
def IsExpandedProfileLocal (n : ℕ) (q : ℕ → ℝ) : Prop :=
  q 1 = 0 ∧
  (∀ k, 1 ≤ k → k ≤ n → 0 ≤ q k) ∧
  (∀ k, 1 ≤ k → k < n → q k ≤ q (k + 1)) ∧
  (∀ k, 2 ≤ k → k < n →
    q (k + 1) / (k : ℝ) ≤ q k / ((k : ℝ) - 1))

/-- Forma global, com as duas desigualdades impostas a todos os pares
de ordens admissíveis. -/
def IsExpandedProfile (n : ℕ) (q : ℕ → ℝ) : Prop :=
  q 1 = 0 ∧
  (∀ k, 1 ≤ k → k ≤ n → 0 ≤ q k) ∧
  (∀ k l, 1 ≤ k → k ≤ l → l ≤ n → q k ≤ q l) ∧
  (∀ k l, 2 ≤ k → k ≤ l → l ≤ n →
    q l / ((l : ℝ) - 1) ≤ q k / ((k : ℝ) - 1))

/-- Uma cadeia finita de desigualdades adjacentes implica a desigualdade
entre seus extremos. -/
theorem le_of_adjacent_le (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ j, a ≤ j → j < b → f j ≤ f (j + 1)) :
    f a ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
      have hprefix : f a ≤ f b := ih fun j haj hjb =>
        hstep j haj (hjb.trans (Nat.lt_succ_self b))
      exact hprefix.trans (hstep b hab (Nat.lt_succ_self b))

/-- Versão antítona da cadeia finita. -/
theorem le_of_adjacent_ge (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ j, a ≤ j → j < b → f (j + 1) ≤ f j) :
    f b ≤ f a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
      have hprefix : f b ≤ f a := ih fun j haj hjb =>
        hstep j haj (hjb.trans (Nat.lt_succ_self b))
      exact (hstep b hab (Nat.lt_succ_self b)).trans hprefix

/-- As condições locais e globais de realizabilidade ampliada são
equivalentes. -/
theorem isExpandedProfile_iff_local (n : ℕ) (q : ℕ → ℝ) :
    IsExpandedProfile n q ↔ IsExpandedProfileLocal n q := by
  constructor
  · rintro ⟨hzero, hnonneg, hmono, hratio⟩
    refine ⟨hzero, hnonneg, ?_, ?_⟩
    · intro k hk hkn
      exact hmono k (k + 1) hk (by omega) (by omega)
    · intro k hk hkn
      simpa [Nat.cast_add, Nat.cast_one] using
        hratio k (k + 1) hk (by omega) (by omega)
  · rintro ⟨hzero, hnonneg, hmono, hratio⟩
    refine ⟨hzero, hnonneg, ?_, ?_⟩
    · intro k l hk hkl hln
      apply le_of_adjacent_le q hkl
      intro j hkj hjl
      exact hmono j (hk.trans hkj) (hjl.trans_le hln)
    · intro k l hk hkl hln
      let normalized : ℕ → ℝ := fun j => q j / ((j : ℝ) - 1)
      apply le_of_adjacent_ge normalized hkl
      intro j hkj hjl
      dsimp [normalized]
      have hj : 2 ≤ j := hk.trans hkj
      have hjn : j < n := hjl.trans_le hln
      simpa [Nat.cast_add, Nat.cast_one] using hratio j hj hjn

/-- Contribuição de um bloco extremal de ordem `r` observada na ordem
`k`. -/
noncomputable def extremalBlockValue (q : ℕ → ℝ) (k r : ℕ) : ℝ :=
  q r * min 1 (((k : ℝ) - 1) / ((r : ℝ) - 1))

/-- Envoltória dos blocos extremais de ordens de `2` a `n`. -/
noncomputable def extremalEnvelope (q : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if h : 2 ≤ n then
    (Finset.Icc 2 n).sup'
      (by simpa using (Finset.nonempty_Icc.mpr h))
      (extremalBlockValue q k)
  else 0

theorem extremalBlockValue_self (q : ℕ → ℝ) (k : ℕ) (hk : 2 ≤ k) :
    extremalBlockValue q k k = q k := by
  have hkcast : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hden : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hratio : ((k : ℝ) - 1) / ((k : ℝ) - 1) = 1 := by
    exact div_self (ne_of_gt hden)
  simp [extremalBlockValue, hratio]

/-- Cada bloco da construção inversa fica abaixo da coordenada-alvo
na mesma ordem. -/
theorem extremalBlockValue_le_target {q : ℕ → ℝ} {n k r : ℕ}
    (hq : IsExpandedProfile n q)
    (hk : 2 ≤ k) (hkn : k ≤ n)
    (hr : 2 ≤ r) (hrn : r ≤ n) :
    extremalBlockValue q k r ≤ q k := by
  rcases hq with ⟨_hzero, _hnonneg, hmono, hratio⟩
  have hkcast : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hrcast : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r by omega)
  have hkden : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hrden : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  by_cases hrk : r ≤ k
  · have hrkCast : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
    have hdenle : (r : ℝ) - 1 ≤ (k : ℝ) - 1 := by linarith
    have hone : (1 : ℝ) ≤ ((k : ℝ) - 1) / ((r : ℝ) - 1) :=
      (le_div_iff₀ hrden).2 (by simpa using hdenle)
    rw [extremalBlockValue, min_eq_left hone]
    simpa using hmono r k (by omega) hrk hkn
  · have hkr : k ≤ r := by omega
    have hkrCast : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
    have hnumle : (k : ℝ) - 1 ≤ (r : ℝ) - 1 := by linarith
    have hleone : ((k : ℝ) - 1) / ((r : ℝ) - 1) ≤ (1 : ℝ) :=
      (div_le_iff₀ hrden).2 (by simpa using hnumle)
    rw [extremalBlockValue, min_eq_right hleone]
    have hnormalized := hratio k r hk hkr hrn
    calc
      q r * (((k : ℝ) - 1) / ((r : ℝ) - 1)) =
          (q r / ((r : ℝ) - 1)) * ((k : ℝ) - 1) := by ring
      _ ≤ (q k / ((k : ℝ) - 1)) * ((k : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hnormalized (le_of_lt hkden)
      _ = q k := by field_simp [ne_of_gt hkden]

/-- Teorema de construção inversa por blocos extremais: a envoltória
reproduz exatamente o perfil prescrito em todas as ordens entre `2` e
`n`. -/
theorem extremalEnvelope_eq_target {q : ℕ → ℝ} {n k : ℕ}
    (hq : IsExpandedProfile n q) (hk : 2 ≤ k) (hkn : k ≤ n) :
    extremalEnvelope q n k = q k := by
  have hn : 2 ≤ n := hk.trans hkn
  rw [extremalEnvelope, dif_pos hn]
  let family := Finset.Icc 2 n
  have hfamily : family.Nonempty := by
    simpa [family] using (Finset.nonempty_Icc.mpr hn)
  apply le_antisymm
  · rw [Finset.sup'_le_iff hfamily]
    intro r hr
    have hrBounds := Finset.mem_Icc.mp hr
    exact extremalBlockValue_le_target hq hk hkn hrBounds.1 hrBounds.2
  · calc
      q k = extremalBlockValue q k k :=
        (extremalBlockValue_self q k hk).symm
      _ ≤ family.sup' hfamily (extremalBlockValue q k) := by
        apply Finset.le_sup'
        exact Finset.mem_Icc.mpr ⟨hk, hkn⟩

/-- Depois da última ordem prescrita, todos os blocos saturam e a
envoltória permanece igual à última coordenada do perfil. -/
theorem extremalEnvelope_saturates {q : ℕ → ℝ} {n k : ℕ}
    (hq : IsExpandedProfile n q) (hn : 2 ≤ n) (hnk : n ≤ k) :
    extremalEnvelope q n k = q n := by
  rw [extremalEnvelope, dif_pos hn]
  let family := Finset.Icc 2 n
  have hfamily : family.Nonempty := by
    simpa [family] using (Finset.nonempty_Icc.mpr hn)
  rcases hq with ⟨_hzero, _hnonneg, hmono, _hratio⟩
  apply le_antisymm
  · rw [Finset.sup'_le_iff hfamily]
    intro r hr
    have hrBounds := Finset.mem_Icc.mp hr
    have hrdenCast : (1 : ℝ) < (r : ℝ) := by
      exact_mod_cast (show 1 < r by omega)
    have hrden : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    have hrk : r ≤ k := hrBounds.2.trans hnk
    have hrkCast : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
    have hone : (1 : ℝ) ≤ ((k : ℝ) - 1) / ((r : ℝ) - 1) := by
      apply (le_div_iff₀ hrden).2
      linarith
    rw [extremalBlockValue, min_eq_left hone]
    simpa using hmono r n (by omega) hrBounds.2 le_rfl
  · calc
      q n = extremalBlockValue q k n := by
        have hnCast : (1 : ℝ) < (n : ℝ) := by
          exact_mod_cast (show 1 < n by omega)
        have hnden : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have hnkCast : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
        have hone : (1 : ℝ) ≤ ((k : ℝ) - 1) / ((n : ℝ) - 1) := by
          apply (le_div_iff₀ hnden).2
          linarith
        simp [extremalBlockValue, min_eq_left hone]
      _ ≤ family.sup' hfamily (extremalBlockValue q k) := by
        apply Finset.le_sup'
        exact Finset.mem_Icc.mpr ⟨hn, le_rfl⟩

/-- Na ordem um, todos os blocos extremais têm valor zero. -/
theorem extremalEnvelope_one (q : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    extremalEnvelope q n 1 = 0 := by
  rw [extremalEnvelope, dif_pos hn]
  let family := Finset.Icc 2 n
  have hfamily : family.Nonempty := by
    simpa [family] using (Finset.nonempty_Icc.mpr hn)
  apply le_antisymm
  · rw [Finset.sup'_le_iff hfamily]
    intro r hr
    have hrBounds := Finset.mem_Icc.mp hr
    have hrdenCast : (1 : ℝ) < (r : ℝ) := by
      exact_mod_cast (show 1 < r by omega)
    have hrden : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    have hzeroRatio : (((1 : ℕ) : ℝ) - 1) / ((r : ℝ) - 1) = 0 := by
      norm_num
    simp [extremalBlockValue, hzeroRatio]
  · have htwo : 2 ∈ family := by simp [family, hn]
    calc
      (0 : ℝ) = extremalBlockValue q 1 2 := by
        norm_num [extremalBlockValue]
      _ ≤ family.sup' hfamily (extremalBlockValue q 1) :=
        Finset.le_sup' _ htwo

/-- Um bloco não negativo é monótono na ordem observada. -/
theorem extremalBlockValue_mono_order {c : ℕ → ℝ} {k l r : ℕ}
    (hc : 0 ≤ c r) (hr : 2 ≤ r) (hkl : k ≤ l) :
    extremalBlockValue c k r ≤ extremalBlockValue c l r := by
  have hrCast : (1 : ℝ) < (r : ℝ) := by
    exact_mod_cast (show 1 < r by omega)
  have hrden : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hklCast : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
  have hratio : ((k : ℝ) - 1) / ((r : ℝ) - 1) ≤
      ((l : ℝ) - 1) / ((r : ℝ) - 1) := by
    apply (div_le_div_iff_of_pos_right hrden).2
    linarith
  unfold extremalBlockValue
  exact mul_le_mul_of_nonneg_left (min_le_min_left 1 hratio) hc

/-- Para um bloco fixo, o valor dividido por `k-1` decresce com `k`.
A formulação adjacente evita qualquer hipótese analítica externa. -/
theorem extremalBlockValue_normalized_succ {c : ℕ → ℝ} {k r : ℕ}
    (hc : 0 ≤ c r) (hk : 2 ≤ k) (hr : 2 ≤ r) :
    extremalBlockValue c (k + 1) r / (k : ℝ) ≤
      extremalBlockValue c k r / ((k : ℝ) - 1) := by
  have hkCast : (1 : ℝ) < (k : ℝ) := by
    exact_mod_cast (show 1 < k by omega)
  have hkden : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hrCast : (1 : ℝ) < (r : ℝ) := by
    exact_mod_cast (show 1 < r by omega)
  have hrden : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  by_cases hrk : r ≤ k
  · have hrkCast : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
    have honeK : (1 : ℝ) ≤ ((k : ℝ) - 1) / ((r : ℝ) - 1) := by
      apply (le_div_iff₀ hrden).2
      linarith
    have honeSucc : (1 : ℝ) ≤
        (((k + 1 : ℕ) : ℝ) - 1) / ((r : ℝ) - 1) := by
      apply (le_div_iff₀ hrden).2
      norm_num [Nat.cast_add, Nat.cast_one]
      linarith
    rw [extremalBlockValue, min_eq_left honeSucc,
      extremalBlockValue, min_eq_left honeK]
    have hdenOrder : (k : ℝ) - 1 ≤ (k : ℝ) := by linarith
    apply (div_le_div_iff₀ hkpos hkden).2
    have hcOne : 0 ≤ c r * (1 : ℝ) := by simpa using hc
    exact mul_le_mul_of_nonneg_left hdenOrder hcOne
  · have hsuccR : k + 1 ≤ r := by omega
    have hsuccRCast : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hsuccR
    have hsuccCastEq : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by
      norm_num [Nat.cast_add, Nat.cast_one]
    have hkRCast : (k : ℝ) ≤ (r : ℝ) := by
      rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by norm_num]
        at hsuccRCast
      linarith
    have hleK : ((k : ℝ) - 1) / ((r : ℝ) - 1) ≤ (1 : ℝ) := by
      apply (div_le_iff₀ hrden).2
      linarith
    have hleSucc : (((k + 1 : ℕ) : ℝ) - 1) /
        ((r : ℝ) - 1) ≤ (1 : ℝ) := by
      apply (div_le_iff₀ hrden).2
      rw [hsuccCastEq]
      linarith
    rw [extremalBlockValue, min_eq_right hleSucc,
      extremalBlockValue, min_eq_right hleK]
    rw [hsuccCastEq]
    apply le_of_eq
    field_simp [ne_of_gt hkpos, ne_of_gt hkden, ne_of_gt hrden]
    ring

/-- A envoltória de blocos com coeficientes não negativos satisfaz os
axiomas locais de um perfil ampliado. -/
theorem extremalEnvelope_isExpandedProfile {c : ℕ → ℝ} {n : ℕ}
    (hn : 2 ≤ n)
    (hc : ∀ r, 2 ≤ r → r ≤ n → 0 ≤ c r) :
    IsExpandedProfile n (extremalEnvelope c n) := by
  rw [isExpandedProfile_iff_local]
  refine ⟨extremalEnvelope_one c n hn, ?_, ?_, ?_⟩
  · intro k hk hkn
    by_cases hkone : k = 1
    · subst k
      rw [extremalEnvelope_one c n hn]
    · have hk2 : 2 ≤ k := by omega
      rw [extremalEnvelope, dif_pos hn]
      let family := Finset.Icc 2 n
      have hfamily : family.Nonempty := by
        simpa [family] using (Finset.nonempty_Icc.mpr hn)
      have hkMember : k ∈ family := Finset.mem_Icc.mpr ⟨hk2, hkn⟩
      calc
        (0 : ℝ) ≤ extremalBlockValue c k k := by
          rw [extremalBlockValue_self c k hk2]
          exact hc k hk2 hkn
        _ ≤ family.sup' hfamily (extremalBlockValue c k) :=
          Finset.le_sup' _ hkMember
  · intro k hk hkn
    rw [extremalEnvelope, dif_pos hn, extremalEnvelope, dif_pos hn]
    let family := Finset.Icc 2 n
    have hfamily : family.Nonempty := by
      simpa [family] using (Finset.nonempty_Icc.mpr hn)
    rw [Finset.sup'_le_iff hfamily]
    intro r hrMember
    have hrBounds := Finset.mem_Icc.mp hrMember
    calc
      extremalBlockValue c k r ≤ extremalBlockValue c (k + 1) r :=
        extremalBlockValue_mono_order
          (hc r hrBounds.1 hrBounds.2) hrBounds.1 (by omega)
      _ ≤ family.sup' hfamily (extremalBlockValue c (k + 1)) :=
        Finset.le_sup' _ hrMember
  · intro k hk hkn
    rw [extremalEnvelope, dif_pos hn, extremalEnvelope, dif_pos hn]
    let family := Finset.Icc 2 n
    have hfamily : family.Nonempty := by
      simpa [family] using (Finset.nonempty_Icc.mpr hn)
    obtain ⟨r, hrMember, hrMax⟩ :=
      Finset.exists_mem_eq_sup' hfamily (extremalBlockValue c (k + 1))
    have hrBounds := Finset.mem_Icc.mp hrMember
    have hkCast : (1 : ℝ) < (k : ℝ) := by
      exact_mod_cast (show 1 < k by omega)
    have hkden : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    change family.sup' hfamily (extremalBlockValue c (k + 1)) /
        (k : ℝ) ≤
      family.sup' hfamily (extremalBlockValue c k) / ((k : ℝ) - 1)
    rw [hrMax]
    calc
      extremalBlockValue c (k + 1) r / (k : ℝ) ≤
          extremalBlockValue c k r / ((k : ℝ) - 1) :=
        extremalBlockValue_normalized_succ
          (hc r hrBounds.1 hrBounds.2) hk hrBounds.1
      _ ≤ family.sup' hfamily (extremalBlockValue c k) /
          ((k : ℝ) - 1) := by
        exact div_le_div_of_nonneg_right
          (Finset.le_sup' _ hrMember) (le_of_lt hkden)

/-- Realizabilidade por uma família finita de blocos extremais não
negativos. A igualdade é exigida somente nas ordens do perfil. -/
def IsExtremalBlockRealizable (n : ℕ) (q : ℕ → ℝ) : Prop :=
  2 ≤ n ∧ ∃ c : ℕ → ℝ,
    (∀ r, 2 ≤ r → r ≤ n → 0 ≤ c r) ∧
    (∀ k, 1 ≤ k → k ≤ n → q k = extremalEnvelope c n k)

/-- Caracterização necessária e suficiente da realizabilidade
ampliada: exatamente os perfis não negativos e monótonos cujas razões
`q k/(k-1)` são não crescentes admitem a construção inversa por
blocos extremais. -/
theorem extremalBlockRealizable_iff_expandedProfile {n : ℕ}
    (hn : 2 ≤ n) (q : ℕ → ℝ) :
    IsExtremalBlockRealizable n q ↔ IsExpandedProfile n q := by
  constructor
  · rintro ⟨_hn, c, hc, hq⟩
    have hEnvelope := extremalEnvelope_isExpandedProfile hn hc
    rcases hEnvelope with ⟨hzero, hnonneg, hmono, hratio⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hq 1 (by omega) (by omega)]
      exact hzero
    · intro k hk hkn
      rw [hq k hk hkn]
      exact hnonneg k hk hkn
    · intro k l hk hkl hln
      rw [hq k hk (hkl.trans hln), hq l (hk.trans hkl) hln]
      exact hmono k l hk hkl hln
    · intro k l hk hkl hln
      rw [hq l (by omega) hln, hq k (by omega) (hkl.trans hln)]
      exact hratio k l hk hkl hln
  · intro hq
    refine ⟨hn, q, ?_, ?_⟩
    · intro r hr hrn
      exact hq.2.1 r (by omega) hrn
    · intro k hk hkn
      by_cases hkone : k = 1
      · subst k
        rw [extremalEnvelope_one q n hn]
        exact hq.1
      · have hk2 : 2 ≤ k := by omega
        exact (extremalEnvelope_eq_target hq hk2 hkn).symm

/-- Testemunha canônica da construção inversa: o próprio valor `q r`
é o coeficiente do bloco extremal de ordem `r`. -/
theorem canonical_extremal_inverse {n : ℕ} (hn : 2 ≤ n)
    {q : ℕ → ℝ} (hq : IsExpandedProfile n q) :
    ∃ c : ℕ → ℝ,
      (∀ r, 2 ≤ r → r ≤ n → c r = q r ∧ 0 ≤ c r) ∧
      (∀ k, 1 ≤ k → k ≤ n → q k = extremalEnvelope c n k) := by
  refine ⟨q, ?_, ?_⟩
  · intro r hr hrn
    exact ⟨rfl, hq.2.1 r (by omega) hrn⟩
  · intro k hk hkn
    by_cases hkone : k = 1
    · subst k
      rw [extremalEnvelope_one q n hn]
      exact hq.1
    · exact (extremalEnvelope_eq_target hq (by omega) hkn).symm

/-- Tamanho da realização canônica que usa um bloco disjunto com `r`
históricos para cada ordem `r = 2, …, n`. -/
theorem canonical_extremal_total_histories (n : ℕ) (hn : 2 ≤ n) :
    (∑ r ∈ Finset.Icc 2 n, r) = n * (n + 1) / 2 - 1 := by
  have hIcc : Finset.Icc 2 n = Finset.Ico 2 (n + 1) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc]
  have hsplit := Finset.sum_range_add_sum_Ico (fun r : ℕ => r)
    (show 2 ≤ n + 1 by omega)
  have hsum : 1 + (∑ r ∈ Finset.Ico 2 (n + 1), r) =
      n * (n + 1) / 2 := by
    simpa [Finset.sum_range_id, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc] using hsplit
  omega


end PerfisMinimax
