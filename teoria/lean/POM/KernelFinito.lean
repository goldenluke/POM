import Mathlib

namespace POM

/-!
Camada abstrata para testemunhas e suportes duais em problemas finitos.

O arquivo não formaliza ainda a dualidade analítica do kernel. Em vez disso,
assume dualidade fraca, monotonicidade e existência de um ótimo dual em cada
subfamília não vazia, e mecaniza as consequências sobre testemunhas, suporte
e necessidade por remoção.
-/

def IsPrior {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def SupportedOn {ι : Type*} (p : ι → ℝ) (J : Finset ι) : Prop :=
  ∀ i, p i ≠ 0 → i ∈ J

noncomputable def priorSupport {ι : Type*} [Fintype ι] (p : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => p i ≠ 0

def IsWitness {ι : Type*} [Fintype ι]
    (risk : Finset ι → ℝ) (J : Finset ι) : Prop :=
  risk J = risk Finset.univ

def IsDualOptimal {ι : Type*} [Fintype ι]
    (risk : Finset ι → ℝ) (dualValue : (ι → ℝ) → ℝ) (p : ι → ℝ) : Prop :=
  IsPrior p ∧ dualValue p = risk Finset.univ

theorem supportedOn_priorSupport {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    SupportedOn p (priorSupport p) := by
  classical
  intro i hi
  simp [priorSupport, hi]

theorem priorSupport_nonempty {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : IsPrior p) :
    (priorSupport p).Nonempty := by
  classical
  by_contra hempty
  have hpzero : ∀ i, p i = 0 := by
    intro i
    by_contra hne
    have hmem : i ∈ priorSupport p := supportedOn_priorSupport p i hne
    simp [Finset.not_nonempty_iff_eq_empty.mp hempty] at hmem
  have hsumzero : (∑ i, p i) = 0 := by simp [hpzero]
  linarith [hp.2, hsumzero]

/-- O suporte de qualquer ótimo dual é uma testemunha do risco global. -/
theorem optimalSupport_isWitness {ι : Type*} [Fintype ι]
    (risk : Finset ι → ℝ) (dualValue : (ι → ℝ) → ℝ)
    (p : ι → ℝ) (J : Finset ι)
    (hmono : ∀ A B : Finset ι, A ⊆ B → risk A ≤ risk B)
    (hweak : ∀ q : ι → ℝ, ∀ A : Finset ι,
      IsPrior q → SupportedOn q A → dualValue q ≤ risk A)
    (hp : IsDualOptimal risk dualValue p)
    (hsupport : SupportedOn p J) :
    IsWitness risk J := by
  have hlower : dualValue p ≤ risk J := hweak p J hp.1 hsupport
  have hupper : risk J ≤ risk Finset.univ := hmono J Finset.univ (by simp)
  unfold IsWitness
  have hlower' : risk Finset.univ ≤ risk J := by
    calc
      risk Finset.univ = dualValue p := hp.2.symm
      _ ≤ risk J := hlower
  exact le_antisymm hupper hlower'

/-- Toda testemunha contém o suporte de algum ótimo dual. -/
theorem witness_has_optimalPrior {ι : Type*} [Fintype ι]
    (risk : Finset ι → ℝ) (dualValue : (ι → ℝ) → ℝ)
    (J : Finset ι) (hJ : J.Nonempty)
    (hstrong : ∀ A : Finset ι, A.Nonempty →
      ∃ p : ι → ℝ, IsPrior p ∧ SupportedOn p A ∧ dualValue p = risk A)
    (hW : IsWitness risk J) :
    ∃ p : ι → ℝ, IsDualOptimal risk dualValue p ∧ SupportedOn p J := by
  rcases hstrong J hJ with ⟨p, hp, hs, hv⟩
  refine ⟨p, ⟨hp, ?_⟩, hs⟩
  exact hv.trans hW

/-- Existir testemunha de tamanho `k` equivale a existir ótimo dual com
    suporte de tamanho `k`, sob as hipóteses abstratas de dualidade. -/
theorem witness_cardinality_iff_optimalSupport {ι : Type*} [Fintype ι]
    (risk : Finset ι → ℝ) (dualValue : (ι → ℝ) → ℝ) (k : ℕ)
    (hmono : ∀ A B : Finset ι, A ⊆ B → risk A ≤ risk B)
    (hweak : ∀ q : ι → ℝ, ∀ A : Finset ι,
      IsPrior q → SupportedOn q A → dualValue q ≤ risk A)
    (hstrong : ∀ A : Finset ι, A.Nonempty →
      ∃ p : ι → ℝ, IsPrior p ∧ SupportedOn p A ∧ dualValue p = risk A) :
    (∃ J : Finset ι, J.Nonempty ∧ J.card ≤ k ∧ IsWitness risk J) ↔
    (∃ p : ι → ℝ, IsDualOptimal risk dualValue p ∧ (priorSupport p).card ≤ k) := by
  classical
  constructor
  · rintro ⟨J, hJ, hcard, hW⟩
    rcases witness_has_optimalPrior risk dualValue J hJ hstrong hW with ⟨p, hp, hs⟩
    refine ⟨p, hp, ?_⟩
    apply (Finset.card_le_card ?_).trans hcard
    intro i hi
    have hne : p i ≠ 0 := by simpa [priorSupport] using hi
    exact hs i hne
  · rintro ⟨p, hp, hcard⟩
    let J := priorSupport p
    have hJ : J.Nonempty := priorSupport_nonempty p hp.1
    refine ⟨J, hJ, hcard, ?_⟩
    exact optimalSupport_isWitness risk dualValue p J hmono hweak hp
      (supportedOn_priorSupport p)

/-- Forma de subnível da identidade entre o perfil de cardinalidade e a
otimização dual restrita a priors esparsos. -/
theorem boundedRisk_iff_sparseDualBound {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (risk : Finset ι → ℝ) (dualValue : (ι → ℝ) → ℝ)
    (k : ℕ) (level : ℝ)
    (hweak : ∀ q : ι → ℝ, ∀ A : Finset ι,
      IsPrior q → SupportedOn q A → dualValue q ≤ risk A)
    (hstrong : ∀ A : Finset ι, A.Nonempty →
      ∃ p : ι → ℝ, IsPrior p ∧ SupportedOn p A ∧ dualValue p = risk A) :
    (∀ J : Finset ι, J.Nonempty → J.card ≤ k → risk J ≤ level) ↔
    (∀ p : ι → ℝ, IsPrior p → (priorSupport p).card ≤ k →
      dualValue p ≤ level) := by
  classical
  constructor
  · intro hfamilies p hp hcard
    let J := priorSupport p
    have hJ : J.Nonempty := priorSupport_nonempty p hp
    exact (hweak p J hp (supportedOn_priorSupport p)).trans
      (hfamilies J hJ hcard)
  · intro hsparse J hJ hcard
    rcases hstrong J hJ with ⟨p, hp, hs, hv⟩
    have hsupportCard : (priorSupport p).card ≤ k := by
      apply (Finset.card_le_card ?_).trans hcard
      intro i hi
      have hne : p i ≠ 0 := by simpa [priorSupport] using hi
      exact hs i hne
    rw [← hv]
    exact hsparse p hp hsupportCard

/-- Um histórico é necessário por remoção se, e somente se, recebe massa
    positiva em todo ótimo dual. -/
theorem necessary_iff_positive_in_every_optimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (risk : Finset ι → ℝ) (dualValue : (ι → ℝ) → ℝ) (i : ι)
    (hrest : (Finset.univ.erase i).Nonempty)
    (hmono : ∀ A B : Finset ι, A ⊆ B → risk A ≤ risk B)
    (hweak : ∀ q : ι → ℝ, ∀ A : Finset ι,
      IsPrior q → SupportedOn q A → dualValue q ≤ risk A)
    (hstrong : ∀ A : Finset ι, A.Nonempty →
      ∃ p : ι → ℝ, IsPrior p ∧ SupportedOn p A ∧ dualValue p = risk A) :
    risk (Finset.univ.erase i) < risk Finset.univ ↔
      ∀ p : ι → ℝ, IsDualOptimal risk dualValue p → p i ≠ 0 := by
  classical
  constructor
  · intro hnecessary p hp hzero
    have hs : SupportedOn p (Finset.univ.erase i) := by
      intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro hji
      subst j
      exact hj hzero
    have hlower := hweak p (Finset.univ.erase i) hp.1 hs
    rw [hp.2] at hlower
    exact (not_le_of_gt hnecessary) hlower
  · intro hall
    have hle : risk (Finset.univ.erase i) ≤ risk Finset.univ :=
      hmono _ _ (by simp)
    by_contra hnot
    have heq : risk (Finset.univ.erase i) = risk Finset.univ := by
      apply le_antisymm hle
      exact le_of_not_gt hnot
    rcases hstrong (Finset.univ.erase i) hrest with ⟨p, hp, hs, hv⟩
    have hopt : IsDualOptimal risk dualValue p := by
      exact ⟨hp, hv.trans heq⟩
    have hpositive := hall p hopt
    have hzero : p i = 0 := by
      by_contra hne
      have hmem := hs i hne
      simp at hmem
    exact hpositive hzero

end POM
