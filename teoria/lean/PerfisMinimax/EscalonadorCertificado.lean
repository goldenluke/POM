import Mathlib.Data.List.MinMax
import PerfisMinimax.AlgoritmosCertificados

namespace PerfisMinimax

/-!
Escalonador bilateral executável.

A implementação percorre listas finitas, elimina candidatos certificados e
devolve uma candidata somente quando o gap global entre a menor cota superior
e a menor cota inferior está dentro da tolerância. A correção é provada para
a própria função executável, não apenas para uma escolha clássica abstrata.
-/

/-- Remove por decisão executável todos os candidatos cuja cota inferior já
é dominada pela incumbente. -/
def executableBilateralSurvivors {R : Type*}
    (candidates : List R) (lower upper : R → ℚ) (incumbent : ℚ) : List R :=
  candidates.filter fun candidate =>
    bilateralDecision (lower candidate) (upper candidate) incumbent ≠
      .discard

theorem executableBilateralSurvivors_sublist {R : Type*}
    (candidates : List R) (lower upper : R → ℚ) (incumbent : ℚ) :
    List.Sublist
      (executableBilateralSurvivors candidates lower upper incumbent)
      candidates := by
  exact List.filter_sublist

/-- Todo candidato removido da lista foi descartado pela regra certificada. -/
theorem not_mem_survivors_implies_discard {R : Type*}
    [DecidableEq R]
    (candidates : List R) (lower upper : R → ℚ) (incumbent : ℚ)
    (candidate : R) (hmember : candidate ∈ candidates)
    (hremoved : candidate ∉
      executableBilateralSurvivors candidates lower upper incumbent) :
    bilateralDecision (lower candidate) (upper candidate) incumbent =
      .discard := by
  by_contra hne
  apply hremoved
  simp [executableBilateralSurvivors, hmember, hne]

/-- A remoção efetuada pelo escalonador é segura para qualquer risco contido
no intervalo certificado. -/
theorem executableBilateralRemoval_sound {R : Type*}
    [DecidableEq R]
    (candidates : List R) (risk lower upper : R → ℚ) (incumbent : ℚ)
    (candidate : R) (hmember : candidate ∈ candidates)
    (hremoved : candidate ∉
      executableBilateralSurvivors candidates lower upper incumbent)
    (hlower : lower candidate ≤ risk candidate) :
    incumbent ≤ risk candidate := by
  exact bilateralDecision_discard_sound
    (lower candidate) (risk candidate) (upper candidate) incumbent hlower
    (not_mem_survivors_implies_discard candidates lower upper incumbent
      candidate hmember hremoved)

/-- Escolha executável: devolve a candidata de menor cota superior somente
quando o gap global para a menor cota inferior não excede `epsilon`. -/
def certifiedSchedulerChoice {R : Type*}
    (candidates : List R) (lower upper : R → ℚ) (epsilon : ℚ) : Option R :=
  match candidates.argmin upper, candidates.argmin lower with
  | some upperCandidate, some lowerCandidate =>
      if upper upperCandidate - lower lowerCandidate ≤ epsilon then
        some upperCandidate
      else none
  | _, _ => none

theorem certifiedSchedulerChoice_mem {R : Type*}
    (candidates : List R) (lower upper : R → ℚ) (epsilon : ℚ)
    (chosen : R)
    (hchoice : certifiedSchedulerChoice candidates lower upper epsilon =
      some chosen) :
    chosen ∈ candidates := by
  unfold certifiedSchedulerChoice at hchoice
  cases hupper : candidates.argmin upper with
  | none => simp [hupper] at hchoice
  | some upperCandidate =>
      cases hlower : candidates.argmin lower with
      | none => simp [hupper, hlower] at hchoice
      | some lowerCandidate =>
          by_cases hgap :
              upper upperCandidate - lower lowerCandidate ≤ epsilon
          · simp [hupper, hlower, hgap] at hchoice
            subst chosen
            exact List.argmin_mem (f := upper) (by simp [hupper])
          · simp [hupper, hlower, hgap] at hchoice

/-- A saída do escalonador satisfaz o critério de gap que a fez parar. -/
theorem certifiedSchedulerChoice_gap {R : Type*}
    (candidates : List R) (lower upper : R → ℚ) (epsilon : ℚ)
    (chosen : R)
    (hchoice : certifiedSchedulerChoice candidates lower upper epsilon =
      some chosen) :
    ∃ lowerCandidate ∈ candidates,
      upper chosen - lower lowerCandidate ≤ epsilon ∧
      (∀ candidate ∈ candidates,
        upper chosen ≤ upper candidate) ∧
      ∀ candidate ∈ candidates,
        lower lowerCandidate ≤ lower candidate := by
  unfold certifiedSchedulerChoice at hchoice
  cases hupper : candidates.argmin upper with
  | none => simp [hupper] at hchoice
  | some upperCandidate =>
      cases hlower : candidates.argmin lower with
      | none => simp [hupper, hlower] at hchoice
      | some lowerCandidate =>
          by_cases hgap :
              upper upperCandidate - lower lowerCandidate ≤ epsilon
          · simp [hupper, hlower, hgap] at hchoice
            subst chosen
            have hupperMem : upperCandidate ∈ candidates.argmin upper := by
              simp [hupper]
            have hlowerMem : lowerCandidate ∈ candidates.argmin lower := by
              simp [hlower]
            refine ⟨lowerCandidate, List.argmin_mem hlowerMem,
              hgap, ?_, ?_⟩
            · intro candidate hcandidate
              exact List.le_of_mem_argmin hcandidate hupperMem
            · intro candidate hcandidate
              exact List.le_of_mem_argmin hcandidate hlowerMem
          · simp [hupper, hlower, hgap] at hchoice

/-- Correção ponta a ponta do escalonador executável. Se ele devolve uma
candidata, essa candidata é `epsilon`-ótima em relação a toda a lista. -/
theorem certifiedSchedulerChoice_sound {R : Type*}
    (candidates : List R) (risk lower upper : R → ℚ) (epsilon : ℚ)
    (chosen : R)
    (hchoice : certifiedSchedulerChoice candidates lower upper epsilon =
      some chosen)
    (hlower : ∀ candidate ∈ candidates,
      lower candidate ≤ risk candidate)
    (hupper : ∀ candidate ∈ candidates,
      risk candidate ≤ upper candidate) :
    ∀ candidate ∈ candidates,
      risk chosen ≤ risk candidate + epsilon := by
  obtain ⟨lowerCandidate, hlowerMember, hgap,
      hupperMinimum, hlowerMinimum⟩ :=
    certifiedSchedulerChoice_gap candidates lower upper epsilon chosen hchoice
  have hchosenMember :=
    certifiedSchedulerChoice_mem candidates lower upper epsilon chosen hchoice
  intro candidate hcandidate
  calc
    risk chosen ≤ upper chosen := hupper chosen hchosenMember
    _ ≤ lower lowerCandidate + epsilon := by linarith
    _ ≤ lower candidate + epsilon := by
      linarith [hlowerMinimum candidate hcandidate]
    _ ≤ risk candidate + epsilon := by
      linarith [hlower candidate hcandidate]

end PerfisMinimax
