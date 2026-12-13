import PerfisMinimax.Estrelas

namespace PerfisMinimax

/-!
  Formalização do núcleo finito do perfil de estrelas heterogêneas.
  starRatio é a razão fechada de uma testemunha de folhas e
  starProfile é o máximo finito das razões com cardinalidade limitada.
-/

noncomputable def starRatio {ι : Type*} (w b : ι → ℝ)
    (s0 : ℝ) (s : ι → ℝ) (T : Finset ι) : ℝ :=
  (∑ j ∈ T, w j * |b j|) / (s0 + ∑ j ∈ T, w j * s j)

noncomputable def starProfile {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w b : ι → ℝ) (s0 : ℝ) (s : ι → ℝ) (l : ℕ) : ℝ :=
  (Finset.univ.powerset.filter (fun T => T.card ≤ l)).sup'
    (by
      refine ⟨∅, ?_⟩
      simp) (starRatio w b s0 s)

theorem starRatio_nonneg {ι : Type*} (w b s : ι → ℝ) (s0 : ℝ)
    (T : Finset ι) (hs0 : 0 ≤ s0)
    (hw : ∀ j ∈ T, 0 ≤ w j) (hs : ∀ j ∈ T, 0 ≤ s j) :
    0 ≤ starRatio w b s0 s T := by
  unfold starRatio
  apply div_nonneg
  · exact Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (abs_nonneg _)
  · have hsum : 0 ≤ ∑ j ∈ T, w j * s j :=
      Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (hs j hj)
    linarith

theorem starProfile_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w b s : ι → ℝ) (s0 : ℝ) (l : ℕ) (e : ℝ) :
    starProfile w b s0 s l ≤ e ↔
      ∀ T : Finset ι, T.card ≤ l → starRatio w b s0 s T ≤ e := by
  classical
  unfold starProfile
  let S := Finset.univ.powerset.filter (fun T : Finset ι => T.card ≤ l)
  have hS : S.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [S]
  constructor
  · intro h T hT
    have hmem : T ∈ S := by simp [S, hT]
    exact (Finset.le_sup' (starRatio w b s0 s) hmem).trans h
  · intro h
    apply Finset.sup'_le hS
    intro T hT
    have hT' : T.card ≤ l := by simpa [S] using hT
    exact h T hT'

theorem star_feasible_ratio_iff {ι : Type*} (J : Finset ι)
    (w b s : ι → ℝ) (s0 e : ℝ)
    (he : 0 ≤ e) (hs0 : 0 < s0)
    (hw : ∀ j ∈ J, 0 ≤ w j) (hs : ∀ j ∈ J, 0 ≤ s j) :
    (∃ a : ι → ℝ, (∀ j ∈ J, |a j - b j| ≤ e * s j) ∧
      (∑ j ∈ J, w j * |a j|) ≤ e * s0) ↔
    ∀ T : Finset ι, T ⊆ J → starRatio w b s0 s T ≤ e := by
  classical
  rw [star_feasible_iff J w b s s0 e he hw hs]
  have hsum_expand (U : Finset ι) :
      (∑ j ∈ U, w j * (|b j| - e * s j)) =
        (∑ j ∈ U, w j * |b j|) - e * (∑ j ∈ U, w j * s j) := by
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  constructor
  · intro h T hTJ
    have hterm : ∀ j ∈ T,
        w j * (|b j| - e * s j) ≤
          w j * max 0 (|b j| - e * s j) := by
      intro j hj
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hw j (hTJ hj))
    have hsum : (∑ j ∈ T, w j * (|b j| - e * s j)) ≤ e * s0 := by
      calc
        (∑ j ∈ T, w j * (|b j| - e * s j)) ≤
            ∑ j ∈ T, w j * max 0 (|b j| - e * s j) :=
          Finset.sum_le_sum hterm
        _ ≤ ∑ j ∈ J, w j * max 0 (|b j| - e * s j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hTJ
            (fun j hj hnot => mul_nonneg (hw j hj) (le_max_left _ _))
        _ ≤ e * s0 := h
    have hden : 0 < s0 + ∑ j ∈ T, w j * s j := by
      have hsum' : 0 ≤ ∑ j ∈ T, w j * s j :=
        Finset.sum_nonneg fun j hj => mul_nonneg (hw j (hTJ hj)) (hs j (hTJ hj))
      linarith
    apply (ratio_iff _ _ s0 e hden).2
    rw [hsum_expand] at hsum
    exact hsum
  · intro h
    let P := J.filter (fun j => 0 < |b j| - e * s j)
    have hP : P ⊆ J := Finset.filter_subset _ _
    have hratio := h P hP
    have hsum : (∑ j ∈ P, w j * (|b j| - e * s j)) ≤ e * s0 := by
      have hden : 0 < s0 + ∑ j ∈ P, w j * s j := by
        have hsum' : 0 ≤ ∑ j ∈ P, w j * s j :=
          Finset.sum_nonneg fun j hj => mul_nonneg (hw j (hP hj)) (hs j (hP hj))
        linarith
      have hratio' := (ratio_iff _ _ s0 e hden).1 hratio
      rw [hsum_expand]
      exact hratio'
    have hrewrite :
        (∑ j ∈ J, w j * max 0 (|b j| - e * s j)) =
          ∑ j ∈ P, w j * (|b j| - e * s j) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hp : 0 < |b j| - e * s j
      · simp [P, hp, max_eq_right (le_of_lt hp)]
      · have hp' : |b j| - e * s j ≤ 0 := le_of_not_gt hp
        simp [P, hp, max_eq_left hp']
    rw [hrewrite]
    exact hsum

theorem starProfile_le_iff_feasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w b s : ι → ℝ) (s0 e : ℝ) (l : ℕ)
    (he : 0 ≤ e) (hs0 : 0 < s0)
    (hw : ∀ j, 0 ≤ w j) (hs : ∀ j, 0 ≤ s j) :
    starProfile w b s0 s l ≤ e ↔
      ∀ J : Finset ι, J.card ≤ l →
        (∃ a : ι → ℝ, (∀ j ∈ J, |a j - b j| ≤ e * s j) ∧
          (∑ j ∈ J, w j * |a j|) ≤ e * s0) := by
  constructor
  · intro h
    intro J hJ
    apply (star_feasible_ratio_iff J w b s s0 e he hs0
      (by intro j hj; exact hw j) (by intro j hj; exact hs j)).2
    intro T hTJ
    apply (starProfile_le_iff w b s s0 l e).1 h
    exact (Finset.card_le_card hTJ).trans hJ
  · intro h
    apply (starProfile_le_iff w b s s0 l e).2
    intro T hT
    have hTfeas := h T hT
    exact (star_feasible_ratio_iff T w b s s0 e he hs0
      (by intro j hj; exact hw j) (by intro j hj; exact hs j)).1 hTfeas T
      (by intro j hj; exact hj)

/-- Razão de uma testemunha com folhas uniformes. Se há m folhas no total
    e T é a subfamília selecionada, o valor é |T| / (m + |T|). -/
theorem uniformStarRatio_eq_card {ι : Type*} (T : Finset ι)
    (m : ℕ) (hm : 0 < m) :
    starRatio (fun _ : ι => ((m : ℝ)⁻¹)) (fun _ => 1) 1 (fun _ => 1) T =
      (T.card : ℝ) / ((m : ℝ) + T.card) := by
  unfold starRatio
  simp only [abs_one, mul_one, Finset.sum_const_zero, Finset.sum_const,
    nsmul_eq_mul]
  field_simp

/-- Perfil exato da estrela uniforme em parametrização por folhas.
    Com m folhas totais e no máximo l folhas selecionadas, o perfil é
    l / (m + l). -/
theorem uniformStarProfile_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m l : ℕ) (hm : 0 < m) (hcard : Fintype.card ι = m) (hl : l ≤ m) :
    starProfile (fun _ : ι => ((m : ℝ)⁻¹)) (fun _ => 1) 1 (fun _ => 1) l =
      (l : ℝ) / ((m : ℝ) + l) := by
  apply le_antisymm
  · apply (starProfile_le_iff _ _ _ _ _ _).2
    intro T hT
    rw [uniformStarRatio_eq_card T m hm]
    have hdenT : 0 < (m : ℝ) + T.card := by positivity
    have hdenL : 0 < (m : ℝ) + l := by positivity
    apply (div_le_div_iff₀ hdenT hdenL).2
    have hcardR : (T.card : ℝ) ≤ (l : ℝ) := by exact_mod_cast hT
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    nlinarith
  · have hluniv : l ≤ (Finset.univ : Finset ι).card := by
      simpa [Finset.card_univ, hcard] using hl
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hluniv
    unfold starProfile
    rw [← hTcard, ← uniformStarRatio_eq_card T m hm]
    apply Finset.le_sup'
    simp [hTcard]

end PerfisMinimax
