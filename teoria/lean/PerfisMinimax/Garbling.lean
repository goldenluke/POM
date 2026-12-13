import POM.KernelAnalitico

namespace PerfisMinimax

/-!
Pós-processamento estocástico de kernels finitos.

O módulo constrói explicitamente o kernel composto, puxa decodificadores do
alfabeto pós-processado para o alfabeto original e prova a monotonicidade do
risco minimax de toda subfamília. A última seção eleva a desigualdade ao perfil
cardinal, sem identificar alfabetos de saída distintos.
-/

/-- Um canal de pós-processamento é estocástico linha a linha. -/
def IsStochasticPostprocess {ν ω : Type*} [Fintype ω]
    (Q : ν → ω → ℝ) : Prop :=
  (∀ v w, 0 ≤ Q v w) ∧ ∀ v, ∑ w, Q v w = 1

/-- Composição de um kernel de observação com um canal de
pós-processamento. -/
noncomputable def postprocessKernel {ι ν ω : Type*} [Fintype ν]
    (K : ι → ν → ℝ) (Q : ν → ω → ℝ) : ι → ω → ℝ :=
  fun i w => ∑ v, K i v * Q v w

/-- Um kernel estocástico permanece estocástico após pós-processamento. -/
theorem postprocessKernel_isKernel {ι ν ω : Type*}
    [Fintype ν] [Fintype ω]
    (K : ι → ν → ℝ) (Q : ν → ω → ℝ)
    (hK : POM.IsKernel K) (hQ : IsStochasticPostprocess Q) :
    POM.IsKernel (postprocessKernel K Q) := by
  classical
  constructor
  · intro i w
    unfold postprocessKernel
    exact Finset.sum_nonneg fun v _ =>
      mul_nonneg (hK.1 i v) (hQ.1 v w)
  · intro i
    unfold postprocessKernel
    calc
      (∑ w, ∑ v, K i v * Q v w) =
          ∑ v, ∑ w, K i v * Q v w := Finset.sum_comm
      _ = ∑ v, K i v * ∑ w, Q v w := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.mul_sum]
      _ = ∑ v, K i v := by simp [hQ.2]
      _ = 1 := hK.2 i

/-- Decodificador no experimento original obtido pela média condicional de
um decodificador definido depois do pós-processamento. -/
noncomputable def pullbackAction {ν ω : Type*} [Fintype ω]
    (Q : ν → ω → ℝ) (action : ω → ℝ) : ν → ℝ :=
  fun v => ∑ w, Q v w * action w

/-- Jensen elementar para o valor absoluto sob uma linha estocástica. -/
theorem pullbackAction_abs_le {ν ω : Type*} [Fintype ω]
    (Q : ν → ω → ℝ) (action : ω → ℝ) (target : ℝ)
    (hQ : IsStochasticPostprocess Q) (v : ν) :
    |pullbackAction Q action v - target| ≤
      ∑ w, Q v w * |action w - target| := by
  classical
  have hrewrite :
      pullbackAction Q action v - target =
        ∑ w, Q v w * (action w - target) := by
    unfold pullbackAction
    calc
      (∑ w, Q v w * action w) - target =
          (∑ w, Q v w * action w) - (∑ w, Q v w) * target := by
            rw [hQ.2 v]
            ring
      _ = ∑ w, (Q v w * action w - Q v w * target) := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = ∑ w, Q v w * (action w - target) := by
            apply Finset.sum_congr rfl
            intro w _
            ring
  rw [hrewrite]
  calc
    |∑ w, Q v w * (action w - target)| ≤
        ∑ w, |Q v w * (action w - target)| := by
      simpa using Finset.abs_sum_le_sum_abs
        (fun w => Q v w * (action w - target)) Finset.univ
    _ = ∑ w, Q v w * |action w - target| := by
      apply Finset.sum_congr rfl
      intro w _
      rw [abs_mul, abs_of_nonneg (hQ.1 v w)]

/-- Toda ação no experimento pós-processado induz uma ação no experimento
original cuja perda é menor ou igual, linha a linha. -/
theorem rowLoss_pullback_le_postprocess {ι ν ω : Type*}
    [Fintype ν] [Fintype ω]
    (K : ι → ν → ℝ) (Q : ν → ω → ℝ)
    (target scale : ι → ℝ) (action : ω → ℝ)
    (hK : POM.IsKernel K) (hQ : IsStochasticPostprocess Q)
    (hscale : POM.HasPositiveScale scale) (i : ι) :
    POM.rowLoss K target scale (pullbackAction Q action) i ≤
      POM.rowLoss (postprocessKernel K Q) target scale action i := by
  classical
  unfold POM.rowLoss
  calc
    (∑ v, (K i v / scale i) *
        |pullbackAction Q action v - target i|) ≤
        ∑ v, (K i v / scale i) *
          (∑ w, Q v w * |action w - target i|) := by
      apply Finset.sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_left
        (pullbackAction_abs_le Q action (target i) hQ v)
        (div_nonneg (hK.1 i v) (le_of_lt (hscale i)))
    _ = ∑ w, ((∑ v, K i v * Q v w) / scale i) *
          |action w - target i| := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.sum_div, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = ∑ w, (postprocessKernel K Q i w / scale i) *
          |action w - target i| := by rfl

/-- A desigualdade linha a linha é preservada pelo máximo sobre qualquer
subfamília não vazia. -/
theorem worstLoss_pullback_le_postprocess {ι ν ω : Type*}
    [Fintype ν] [Fintype ω]
    (K : ι → ν → ℝ) (Q : ν → ω → ℝ)
    (target scale : ι → ℝ) (action : ω → ℝ)
    (indices : Finset ι) (hindices : indices.Nonempty)
    (hK : POM.IsKernel K) (hQ : IsStochasticPostprocess Q)
    (hscale : POM.HasPositiveScale scale) :
    POM.worstLoss
        (fun candidate i => POM.rowLoss K target scale candidate i)
        indices hindices (pullbackAction Q action) ≤
      POM.worstLoss
        (fun candidate i =>
          POM.rowLoss (postprocessKernel K Q) target scale candidate i)
        indices hindices action := by
  unfold POM.worstLoss
  apply Finset.sup'_le
  intro i hi
  exact (rowLoss_pullback_le_postprocess
    K Q target scale action hK hQ hscale i).trans
      (Finset.le_sup'
        (fun j => POM.rowLoss (postprocessKernel K Q)
          target scale action j) hi)

/-- Monotonicidade minimax de uma subfamília: garbling não pode diminuir o
risco ótimo. -/
theorem garbling_subfamily_minimax_monotone {ι ν ω : Type*}
    [Fintype ν] [Fintype ω]
    (K : ι → ν → ℝ) (Q : ν → ω → ℝ)
    (target scale : ι → ℝ)
    (indices : Finset ι) (hindices : indices.Nonempty)
    (sourceValue garbledValue : ℝ)
    (hK : POM.IsKernel K) (hQ : IsStochasticPostprocess Q)
    (hscale : POM.HasPositiveScale scale)
    (hsource : POM.IsMinimaxValue
      (fun action i => POM.rowLoss K target scale action i)
      indices hindices sourceValue)
    (hgarbled : POM.IsMinimaxValue
      (fun action i =>
        POM.rowLoss (postprocessKernel K Q) target scale action i)
      indices hindices garbledValue) :
    sourceValue ≤ garbledValue := by
  rcases hgarbled.2 with ⟨garbledAction, hgarbledAction⟩
  calc
    sourceValue ≤ POM.worstLoss
        (fun action i => POM.rowLoss K target scale action i)
        indices hindices (pullbackAction Q garbledAction) :=
      hsource.1 _
    _ ≤ POM.worstLoss
        (fun action i =>
          POM.rowLoss (postprocessKernel K Q) target scale action i)
        indices hindices garbledAction :=
      worstLoss_pullback_le_postprocess K Q target scale garbledAction
        indices hindices hK hQ hscale
    _ = garbledValue := hgarbledAction

/-- Escolha canônica do valor minimax de uma subfamília; a ramificação vazia
serve apenas para tornar a função total. -/
noncomputable def kernelSubfamilyRisk {ι ν : Type*} [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (hK : POM.IsKernel K) (hscale : POM.HasPositiveScale scale)
    (indices : Finset ι) : ℝ :=
  if hindices : indices.Nonempty then
    Classical.choose
      (POM.kernelMinimaxValue_exists K target scale hK hscale
        indices hindices)
  else 0

/-- A escolha canônica satisfaz a especificação minimax em toda subfamília
não vazia. -/
theorem kernelSubfamilyRisk_spec {ι ν : Type*} [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (hK : POM.IsKernel K) (hscale : POM.HasPositiveScale scale)
    (indices : Finset ι) (hindices : indices.Nonempty) :
    POM.IsMinimaxValue
      (fun action i => POM.rowLoss K target scale action i)
      indices hindices
      (kernelSubfamilyRisk K target scale hK hscale indices) := by
  unfold kernelSubfamilyRisk
  rw [dif_pos hindices]
  exact Classical.choose_spec
    (POM.kernelMinimaxValue_exists K target scale hK hscale
      indices hindices)

/-- A monotonicidade de garbling para o valor canônico de cada
subfamília. -/
theorem kernelSubfamilyRisk_garbling_monotone {ι ν ω : Type*}
    [Fintype ν] [Fintype ω]
    (K : ι → ν → ℝ) (Q : ν → ω → ℝ)
    (target scale : ι → ℝ)
    (indices : Finset ι) (hindices : indices.Nonempty)
    (hK : POM.IsKernel K) (hQ : IsStochasticPostprocess Q)
    (hscale : POM.HasPositiveScale scale) :
    kernelSubfamilyRisk K target scale hK hscale indices ≤
      kernelSubfamilyRisk (postprocessKernel K Q) target scale
        (postprocessKernel_isKernel K Q hK hQ) hscale indices := by
  apply garbling_subfamily_minimax_monotone
    K Q target scale indices hindices _ _ hK hQ hscale
  · exact kernelSubfamilyRisk_spec K target scale hK hscale
      indices hindices
  · exact kernelSubfamilyRisk_spec (postprocessKernel K Q) target scale
      (postprocessKernel_isKernel K Q hK hQ) hscale indices hindices

/-- Subfamílias não vazias, contidas num universo fixado e com cardinalidade
no máximo `k`. -/
def nonemptySubfamiliesUpTo {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (k : ℕ) : Finset (Finset ι) :=
  indices.powerset.filter fun family =>
    family.Nonempty ∧ family.card ≤ k

theorem nonemptySubfamiliesUpTo_nonempty {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (hindices : indices.Nonempty)
    (k : ℕ) (hk : 1 ≤ k) :
    (nonemptySubfamiliesUpTo indices k).Nonempty := by
  classical
  let i := hindices.choose
  have hi : i ∈ indices := hindices.choose_spec
  refine ⟨{i}, ?_⟩
  simp [nonemptySubfamiliesUpTo, hi, hk]

/-- Perfil cardinal de um kernel, relativo a um universo de históricos. -/
noncomputable def kernelProfileUpTo {ι ν : Type*}
    [Fintype ν] [DecidableEq ι]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (hK : POM.IsKernel K) (hscale : POM.HasPositiveScale scale)
    (indices : Finset ι) (hindices : indices.Nonempty)
    (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  (nonemptySubfamiliesUpTo indices k).sup'
    (nonemptySubfamiliesUpTo_nonempty indices hindices k hk)
    (kernelSubfamilyRisk K target scale hK hscale)

/-- Monotonicidade do perfil cardinal sob qualquer pós-processamento
estocástico. -/
theorem kernelProfileUpTo_garbling_monotone {ι ν ω : Type*}
    [Fintype ν] [Fintype ω] [DecidableEq ι]
    (K : ι → ν → ℝ) (Q : ν → ω → ℝ)
    (target scale : ι → ℝ)
    (indices : Finset ι) (hindices : indices.Nonempty)
    (k : ℕ) (hk : 1 ≤ k)
    (hK : POM.IsKernel K) (hQ : IsStochasticPostprocess Q)
    (hscale : POM.HasPositiveScale scale) :
    kernelProfileUpTo K target scale hK hscale indices hindices k hk ≤
      kernelProfileUpTo (postprocessKernel K Q) target scale
        (postprocessKernel_isKernel K Q hK hQ) hscale
        indices hindices k hk := by
  classical
  unfold kernelProfileUpTo
  apply Finset.sup'_le
  intro family hfamily
  have hdata :
      family ⊆ indices ∧ family.Nonempty ∧ family.card ≤ k := by
    simpa [nonemptySubfamiliesUpTo] using hfamily
  have hnonempty : family.Nonempty := hdata.2.1
  exact (kernelSubfamilyRisk_garbling_monotone K Q target scale
    family hnonempty hK hQ hscale).trans
      (Finset.le_sup'
        (kernelSubfamilyRisk (postprocessKernel K Q) target scale
          (postprocessKernel_isKernel K Q hK hQ) hscale)
        hfamily)

end PerfisMinimax
