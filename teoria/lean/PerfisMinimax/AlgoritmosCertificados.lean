import PerfisMinimax.OtimizacaoAdaptativa

namespace PerfisMinimax

/-!
Correção funcional da busca bilateral sobre catálogos finitos.

O módulo separa as garantias matemáticas do custo de uma implementação:
seleciona uma candidata de menor cota superior, prova as decisões locais de
descarte e aceitação e formaliza dois critérios de parada aproximada -- gaps
individuais e gap global entre o menor limite superior e o menor limite
inferior.
-/

inductive BilateralDecision where
  | discard
  | accept
  | refine
deriving DecidableEq, Repr

/-- Regra executável de decisão bilateral relativa a uma incumbente. -/
def bilateralDecision (lower upper incumbent : ℚ) : BilateralDecision :=
  if incumbent ≤ lower then .discard
  else if upper < incumbent then .accept
  else .refine

theorem bilateralDecision_discard_iff
    (lower upper incumbent : ℚ) :
    bilateralDecision lower upper incumbent = .discard ↔
      incumbent ≤ lower := by
  unfold bilateralDecision
  by_cases hdiscard : incumbent ≤ lower <;>
    by_cases haccept : upper < incumbent <;>
      simp [hdiscard, haccept]

theorem bilateralDecision_accept_iff
    (lower upper incumbent : ℚ) :
    bilateralDecision lower upper incumbent = .accept ↔
      ¬ incumbent ≤ lower ∧ upper < incumbent := by
  unfold bilateralDecision
  by_cases hdiscard : incumbent ≤ lower <;>
    by_cases haccept : upper < incumbent <;>
      simp [hdiscard, haccept]

theorem bilateralDecision_refine_iff
    (lower upper incumbent : ℚ) :
    bilateralDecision lower upper incumbent = .refine ↔
      ¬ incumbent ≤ lower ∧ incumbent ≤ upper := by
  unfold bilateralDecision
  by_cases hdiscard : incumbent ≤ lower <;>
    by_cases haccept : upper < incumbent <;>
      simp [hdiscard, haccept, le_of_not_gt]

/-- Uma decisão executável de descarte é segura sempre que o limite inferior
é válido. -/
theorem bilateralDecision_discard_sound
    (lower risk upper incumbent : ℚ)
    (hlower : lower ≤ risk)
    (hdecision : bilateralDecision lower upper incumbent = .discard) :
    incumbent ≤ risk := by
  exact (bilateralDecision_discard_iff lower upper incumbent).1 hdecision
    |>.trans hlower

/-- Uma decisão executável de aceitação certifica melhoria estrita sempre que
o limite superior é válido. -/
theorem bilateralDecision_accept_sound
    (lower risk upper incumbent : ℚ)
    (hupper : risk ≤ upper)
    (hdecision : bilateralDecision lower upper incumbent = .accept) :
    risk < incumbent := by
  exact hupper.trans_lt
    ((bilateralDecision_accept_iff lower upper incumbent).1 hdecision).2

/-- Escolha canônica de uma candidata de menor cota superior. -/
noncomputable def chooseMinUpper {R : Type*} [DecidableEq R]
    (candidates : Finset R) (hcandidates : candidates.Nonempty)
    (upper : R → ℝ) : R :=
  Classical.choose (Finset.exists_min_image candidates upper hcandidates)

theorem chooseMinUpper_mem {R : Type*} [DecidableEq R]
    (candidates : Finset R) (hcandidates : candidates.Nonempty)
    (upper : R → ℝ) :
    chooseMinUpper candidates hcandidates upper ∈ candidates := by
  exact (Classical.choose_spec
    (Finset.exists_min_image candidates upper hcandidates)).1

theorem chooseMinUpper_le {R : Type*} [DecidableEq R]
    (candidates : Finset R) (hcandidates : candidates.Nonempty)
    (upper : R → ℝ) (candidate : R) (hcandidate : candidate ∈ candidates) :
    upper (chooseMinUpper candidates hcandidates upper) ≤ upper candidate := by
  exact (Classical.choose_spec
    (Finset.exists_min_image candidates upper hcandidates)).2
    candidate hcandidate

/-- Escolha canônica de uma candidata de menor cota inferior. -/
noncomputable def chooseMinLower {R : Type*} [DecidableEq R]
    (candidates : Finset R) (hcandidates : candidates.Nonempty)
    (lower : R → ℝ) : R :=
  Classical.choose (Finset.exists_min_image candidates lower hcandidates)

theorem chooseMinLower_mem {R : Type*} [DecidableEq R]
    (candidates : Finset R) (hcandidates : candidates.Nonempty)
    (lower : R → ℝ) :
    chooseMinLower candidates hcandidates lower ∈ candidates := by
  exact (Classical.choose_spec
    (Finset.exists_min_image candidates lower hcandidates)).1

theorem chooseMinLower_le {R : Type*} [DecidableEq R]
    (candidates : Finset R) (hcandidates : candidates.Nonempty)
    (lower : R → ℝ) (candidate : R) (hcandidate : candidate ∈ candidates) :
    lower (chooseMinLower candidates hcandidates lower) ≤ lower candidate := by
  exact (Classical.choose_spec
    (Finset.exists_min_image candidates lower hcandidates)).2
    candidate hcandidate

/-- Correção do algoritmo que escolhe a menor cota superior quando todo gap
individual é limitado por `epsilon`. -/
theorem chooseMinUpper_approximation {R : Type*} [DecidableEq R]
    (candidates : Finset R) (hcandidates : candidates.Nonempty)
    (risk lower upper : R → ℝ) (epsilon : ℝ)
    (hlower : ∀ r ∈ candidates, lower r ≤ risk r)
    (hupper : ∀ r ∈ candidates, risk r ≤ upper r)
    (hgap : ∀ r ∈ candidates, upper r - lower r ≤ epsilon) :
    ∀ r ∈ candidates,
      risk (chooseMinUpper candidates hcandidates upper) ≤
        risk r + epsilon := by
  intro r hr
  let chosen := chooseMinUpper candidates hcandidates upper
  have hchosenMem : chosen ∈ candidates :=
    chooseMinUpper_mem candidates hcandidates upper
  calc
    risk chosen ≤ upper chosen := hupper chosen hchosenMem
    _ ≤ upper r := chooseMinUpper_le candidates hcandidates upper r hr
    _ ≤ lower r + epsilon := by linarith [hgap r hr]
    _ ≤ risk r + epsilon := by linarith [hlower r hr]

/-- Critério de parada global: basta aproximar o menor limite superior do
menor limite inferior; não é necessário fechar individualmente todos os
intervalos. -/
theorem globalBilateralGap_approximation {R : Type*} [DecidableEq R]
    (candidates : Finset R) (hcandidates : candidates.Nonempty)
    (risk lower upper : R → ℝ) (epsilon : ℝ)
    (hlower : ∀ r ∈ candidates, lower r ≤ risk r)
    (hupper : ∀ r ∈ candidates, risk r ≤ upper r)
    (hglobal :
      upper (chooseMinUpper candidates hcandidates upper) -
          lower (chooseMinLower candidates hcandidates lower) ≤ epsilon) :
    ∀ r ∈ candidates,
      risk (chooseMinUpper candidates hcandidates upper) ≤
        risk r + epsilon := by
  intro r hr
  let chosenUpper := chooseMinUpper candidates hcandidates upper
  let chosenLower := chooseMinLower candidates hcandidates lower
  have hchosenUpperMem : chosenUpper ∈ candidates :=
    chooseMinUpper_mem candidates hcandidates upper
  have hlowerMinimum : lower chosenLower ≤ lower r :=
    chooseMinLower_le candidates hcandidates lower r hr
  calc
    risk chosenUpper ≤ upper chosenUpper :=
      hupper chosenUpper hchosenUpperMem
    _ ≤ lower chosenLower + epsilon := by linarith
    _ ≤ lower r + epsilon := by linarith
    _ ≤ risk r + epsilon := by linarith [hlower r hr]

/-- No modo exato, limites coincidentes para todas as candidatas transformam
a escolha da menor cota superior num ótimo verdadeiro do catálogo. -/
theorem chooseMinUpper_exact_optimal {R : Type*} [DecidableEq R]
    (candidates : Finset R) (hcandidates : candidates.Nonempty)
    (risk lower upper : R → ℝ)
    (hlower : ∀ r ∈ candidates, lower r ≤ risk r)
    (hupper : ∀ r ∈ candidates, risk r ≤ upper r)
    (hexact : ∀ r ∈ candidates, upper r = lower r) :
    ∀ r ∈ candidates,
      risk (chooseMinUpper candidates hcandidates upper) ≤ risk r := by
  intro r hr
  have hchosenMem := chooseMinUpper_mem candidates hcandidates upper
  calc
    risk (chooseMinUpper candidates hcandidates upper) ≤
        upper (chooseMinUpper candidates hcandidates upper) :=
      hupper _ hchosenMem
    _ ≤ upper r := chooseMinUpper_le candidates hcandidates upper r hr
    _ = lower r := hexact r hr
    _ ≤ risk r := hlower r hr

end PerfisMinimax
