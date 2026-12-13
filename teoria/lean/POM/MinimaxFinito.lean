import Mathlib
import POM.KernelAnalitico

namespace POM

/-!
Um teorema minimax convexo finito na forma necessária para o POM.

A prova separa o ortante estritamente abaixo do valor primal da imagem
superior convexa dos vetores de perdas. O funcional separador fornece um prior
não negativo; a normalização de seus coeficientes produz um certificado Bayes
que atinge exatamente o valor minimax.
-/

def strictLowerOrthant {ι : Type*} (value : ℝ) : Set (ι → ℝ) :=
  {y | ∀ i, y i < value}

def upperLossImage {ι E : Type*}
    (domain : Set E) (loss : ι → E → ℝ) : Set (ι → ℝ) :=
  {y | ∃ action ∈ domain, ∀ i, loss i action ≤ y i}

theorem continuousLinearMap_apply_eq_sum_basisFun {ι : Type*} [Fintype ι]
    (functional : (ι → ℝ) →L[ℝ] ℝ) (x : ι → ℝ) :
    functional x =
      ∑ i, x i * functional (Pi.basisFun ℝ ι i) := by
  calc
    functional x = functional
        (∑ i, ((Pi.basisFun ℝ ι).repr x i) • Pi.basisFun ℝ ι i) := by
      rw [(Pi.basisFun ℝ ι).sum_repr x]
    _ = ∑ i, x i * functional (Pi.basisFun ℝ ι i) := by
      simp [Pi.basisFun_repr, smul_eq_mul]

theorem strictLowerOrthant_convex {ι : Type*} [Fintype ι]
    (value : ℝ) : Convex ℝ (strictLowerOrthant (ι := ι) value) := by
  classical
  rw [show strictLowerOrthant (ι := ι) value =
      ⋂ i, {y : ι → ℝ | y i < value} by
    ext y
    simp [strictLowerOrthant]]
  apply convex_iInter
  intro i
  let evaluation : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => y i
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  exact convex_halfSpace_lt evaluation.isLinear value

theorem strictLowerOrthant_open {ι : Type*} [Fintype ι]
    (value : ℝ) : IsOpen (strictLowerOrthant (ι := ι) value) := by
  rw [show strictLowerOrthant (ι := ι) value =
      ⋂ i, {y : ι → ℝ | y i < value} by
    ext y
    simp [strictLowerOrthant]]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_apply i) continuous_const

theorem upperLossImage_convex {ι E : Type*}
    [AddCommGroup E] [Module ℝ E]
    (domain : Set E) (loss : ι → E → ℝ)
    (hdomain : Convex ℝ domain)
    (hloss : ∀ i, ConvexOn ℝ domain (loss i)) :
    Convex ℝ (upperLossImage domain loss) := by
  intro y hy z hz a b ha hb hab
  rcases hy with ⟨action, haction, hy⟩
  rcases hz with ⟨action', haction', hz⟩
  refine ⟨a • action + b • action',
    hdomain haction haction' ha hb hab, ?_⟩
  intro i
  calc
    loss i (a • action + b • action') ≤
        a • loss i action + b • loss i action' :=
      (hloss i).2 haction haction' ha hb hab
    _ ≤ a • y i + b • z i :=
      add_le_add
        (smul_le_smul_of_nonneg_left (hy i) ha)
        (smul_le_smul_of_nonneg_left (hz i) hb)
    _ = (a • y + b • z) i := rfl

/-- Forma de certificado do minimax convexo com adversário finito. O valor
`value` é assumido como o mínimo atingido do máximo das perdas: `hlower`
expressa a cota inferior para toda ação e `hattain` fornece uma ação ótima. -/
theorem finiteConvexMinimax_certificate {ι E : Type*}
    [Fintype ι] [Nonempty ι]
    [AddCommGroup E] [Module ℝ E]
    (domain : Set E) (loss : ι → E → ℝ) (value : ℝ)
    (hdomain : Convex ℝ domain)
    (hloss : ∀ i, ConvexOn ℝ domain (loss i))
    (hlower : ∀ action ∈ domain, ∃ i, value ≤ loss i action)
    (hattain : ∃ action ∈ domain, ∀ i, loss i action ≤ value) :
    ∃ prior : ι → ℝ,
      IsPrior prior ∧
      (∀ action ∈ domain, value ≤ ∑ i, prior i * loss i action) ∧
      ∃ action ∈ domain, (∀ i, loss i action ≤ value) ∧
        (∑ i, prior i * loss i action) = value := by
  classical
  let lower : Set (ι → ℝ) := strictLowerOrthant value
  let upper : Set (ι → ℝ) := upperLossImage domain loss
  have hdisjoint : Disjoint lower upper := by
    rw [Set.disjoint_left]
    intro y hyLower hyUpper
    rcases hyUpper with ⟨action, haction, hy⟩
    rcases hlower action haction with ⟨i, hi⟩
    exact (not_lt_of_ge hi) ((hy i).trans_lt (hyLower i))
  obtain ⟨functional, separator, hLower, hUpper⟩ :=
    geometric_hahn_banach_open
      (strictLowerOrthant_convex value)
      (strictLowerOrthant_open value)
      (upperLossImage_convex domain loss hdomain hloss)
      hdisjoint
  rcases hattain with ⟨optimal, hoptimalDomain, hoptimal⟩
  let lowVector : ι → ℝ := fun _ => value - 1
  let valueVector : ι → ℝ := fun _ => value
  have hlowVector : lowVector ∈ lower := by
    intro i
    dsimp [lowVector]
    linarith
  have hvalueVector : valueVector ∈ upper := by
    exact ⟨optimal, hoptimalDomain, fun i => hoptimal i⟩
  have hlowSep : functional lowVector < separator :=
    hLower lowVector hlowVector
  have hvalueSep : separator ≤ functional valueVector :=
    hUpper valueVector hvalueVector
  let coefficient : ι → ℝ := fun i =>
    functional (Pi.basisFun ℝ ι i)
  let total : ℝ := ∑ i, coefficient i
  have hfunctional (x : ι → ℝ) :
      functional x = ∑ i, x i * coefficient i := by
    simpa [coefficient] using
      continuousLinearMap_apply_eq_sum_basisFun functional x
  have hconstant (r : ℝ) :
      functional (fun _ : ι => r) = r * total := by
    rw [hfunctional]
    simp [total, Finset.mul_sum]
  have htotalPositive : 0 < total := by
    rw [hconstant (value - 1)] at hlowSep
    rw [hconstant value] at hvalueSep
    nlinarith
  have hcoefficient : ∀ i, 0 ≤ coefficient i := by
    intro i
    by_contra hnonneg
    have hnegative : coefficient i < 0 := lt_of_not_ge hnonneg
    let t : ℝ :=
      (functional valueVector - separator + 1) / (-coefficient i)
    have ht : 0 < t := by
      apply div_pos
      · linarith
      · exact neg_pos.mpr hnegative
    let shifted : ι → ℝ :=
      valueVector + t • Pi.basisFun ℝ ι i
    have hshiftedUpper : shifted ∈ upper := by
      refine ⟨optimal, hoptimalDomain, ?_⟩
      intro j
      have hbasis : 0 ≤ (Pi.basisFun ℝ ι i j : ℝ) := by
        by_cases hij : i = j
        · subst j
          simp
        · simp [Pi.basisFun_apply, Pi.single_apply, hij]
      have hinc : value ≤ shifted j := by
        dsimp [shifted, valueVector]
        exact le_add_of_nonneg_right (mul_nonneg ht.le hbasis)
      exact (hoptimal j).trans hinc
    have hsepShifted := hUpper shifted hshiftedUpper
    have hfunctionalShifted :
        functional shifted = functional valueVector + t * coefficient i := by
      simp [shifted, coefficient]
    have htIdentity :
        functional valueVector + t * coefficient i = separator - 1 := by
      dsimp [t]
      field_simp [ne_of_lt hnegative]
      ring
    rw [hfunctionalShifted, htIdentity] at hsepShifted
    linarith
  let prior : ι → ℝ := fun i => coefficient i / total
  have hpriorNonnegative : ∀ i, 0 ≤ prior i := by
    intro i
    exact div_nonneg (hcoefficient i) htotalPositive.le
  have htotalNonzero : total ≠ 0 := ne_of_gt htotalPositive
  have hpriorSum : ∑ i, prior i = 1 := by
    simp only [prior, ← Finset.sum_div]
    exact div_self htotalNonzero
  have hfunctionalPrior (x : ι → ℝ) :
      functional x = total * ∑ i, prior i * x i := by
    rw [hfunctional]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [prior]
    field_simp [htotalNonzero]
    ring
  have hbayesLower :
      ∀ action ∈ domain, value ≤ ∑ i, prior i * loss i action := by
    intro action haction
    let lossVector : ι → ℝ := fun i => loss i action
    have hlossUpper : lossVector ∈ upper :=
      ⟨action, haction, fun i => le_rfl⟩
    have hsepLoss : separator ≤ functional lossVector :=
      hUpper lossVector hlossUpper
    apply le_of_not_gt
    intro hweightedLt
    let midpoint : ℝ := ((∑ i, prior i * loss i action) + value) / 2
    have hweightedMidpoint :
        (∑ i, prior i * loss i action) < midpoint := by
      dsimp [midpoint]
      linarith
    have hmidpointValue : midpoint < value := by
      dsimp [midpoint]
      linarith
    have hmidpointLower : (fun _ : ι => midpoint) ∈ lower :=
      fun i => hmidpointValue
    have hsepMidpoint := hLower (fun _ : ι => midpoint) hmidpointLower
    have hstrict : functional (fun _ : ι => midpoint) <
        functional lossVector := hsepMidpoint.trans_le hsepLoss
    rw [hconstant midpoint, hfunctionalPrior lossVector] at hstrict
    have hstrict' : total * midpoint <
        total * ∑ i, prior i * loss i action := by
      simpa [lossVector, mul_comm] using hstrict
    have : midpoint < ∑ i, prior i * loss i action := by
      exact (mul_lt_mul_left htotalPositive).mp hstrict'
    exact (not_lt_of_ge hweightedMidpoint.le) this
  have hbayesOptimalLower := hbayesLower optimal hoptimalDomain
  have hbayesOptimalUpper :
      (∑ i, prior i * loss i optimal) ≤ value := by
    calc
      (∑ i, prior i * loss i optimal) ≤ ∑ i, prior i * value := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (hoptimal i) (hpriorNonnegative i)
      _ = value := by
        rw [← Finset.sum_mul, hpriorSum]
        simp
  refine ⟨prior, ⟨hpriorNonnegative, hpriorSum⟩,
    hbayesLower, optimal, hoptimalDomain, hoptimal, ?_⟩
  exact le_antisymm hbayesOptimalUpper hbayesOptimalLower

/-- Especialização do certificado minimax ao risco de um kernel estocástico
finito com perda absoluta normalizada. -/
theorem kernelFiniteMinimax_certificate {ι ν : Type*}
    [Fintype ι] [Nonempty ι] [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ) (value : ℝ)
    (hK : IsKernel K) (hscale : HasPositiveScale scale)
    (hlower : ∀ action : ν → ℝ,
      ∃ i, value ≤ rowLoss K target scale action i)
    (hattain : ∃ action : ν → ℝ,
      ∀ i, rowLoss K target scale action i ≤ value) :
    ∃ prior : ι → ℝ,
      IsPrior prior ∧
      (∀ action, value ≤ bayesLoss K target scale prior action) ∧
      ∃ action, (∀ i, rowLoss K target scale action i ≤ value) ∧
        bayesLoss K target scale prior action = value := by
  have hloss : ∀ i, ConvexOn ℝ (Set.univ : Set (ν → ℝ))
      (fun action => rowLoss K target scale action i) :=
    fun i => rowLoss_convex K target scale hK hscale i
  have hlower' : ∀ action ∈ (Set.univ : Set (ν → ℝ)),
      ∃ i, value ≤ rowLoss K target scale action i :=
    fun action _ => hlower action
  have hattain' : ∃ action ∈ (Set.univ : Set (ν → ℝ)),
      ∀ i, rowLoss K target scale action i ≤ value := by
    rcases hattain with ⟨action, haction⟩
    exact ⟨action, Set.mem_univ _, haction⟩
  rcases finiteConvexMinimax_certificate
      (domain := (Set.univ : Set (ν → ℝ)))
      (loss := fun i action => rowLoss K target scale action i)
      (value := value) convex_univ hloss hlower' hattain' with
    ⟨prior, hprior, hbayesLower, action, _, hrowUpper, hbayesEq⟩
  refine ⟨prior, hprior, ?_, action, hrowUpper, ?_⟩
  · intro candidate
    simpa [bayesLoss] using hbayesLower candidate (Set.mem_univ _)
  · simpa [bayesLoss] using hbayesEq

/-- O certificado minimax do kernel pode ser escolhido com uma ação que
minimiza separadamente cada problema unidimensional por coluna. -/
theorem kernelFiniteMinimax_columnCertificate {ι ν : Type*}
    [Fintype ι] [Nonempty ι] [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ) (value : ℝ)
    (hK : IsKernel K) (hscale : HasPositiveScale scale)
    (hlower : ∀ action : ν → ℝ,
      ∃ i, value ≤ rowLoss K target scale action i)
    (hattain : ∃ action : ν → ℝ,
      ∀ i, rowLoss K target scale action i ≤ value) :
    ∃ prior : ι → ℝ, ∃ action : ν → ℝ,
      IsPrior prior ∧
      (∀ i, rowLoss K target scale action i ≤ value) ∧
      bayesLoss K target scale prior action = value ∧
      ∀ v x,
        columnLoss K target scale prior v (action v) ≤
          columnLoss K target scale prior v x := by
  classical
  rcases kernelFiniteMinimax_certificate
      K target scale value hK hscale hlower hattain with
    ⟨prior, hprior, hbayesLower, action, hrowUpper, hbayesEq⟩
  have hglobal : ∀ candidate,
      bayesLoss K target scale prior action ≤
        bayesLoss K target scale prior candidate := by
    intro candidate
    rw [hbayesEq]
    exact hbayesLower candidate
  exact ⟨prior, action, hprior, hrowUpper, hbayesEq,
    bayesMinimizer_columnMinimizer
      K target scale prior action hglobal⟩

/-- Teorema forte de existência para kernels finitos. A partir apenas das
hipóteses de kernel estocástico e escalas positivas, existem um valor, um prior
menos favorável e uma ação que fecham simultaneamente as cotas primal e Bayes;
a ação também resolve cada problema unidimensional por coluna. -/
theorem kernelFiniteMinimax_exists_certificate {ι ν : Type*}
    [Fintype ι] [Nonempty ι] [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (hK : IsKernel K) (hscale : HasPositiveScale scale) :
    ∃ value : ℝ, ∃ prior : ι → ℝ, ∃ action : ν → ℝ,
      IsPrior prior ∧
      (∀ candidate : ν → ℝ,
        ∃ i, value ≤ rowLoss K target scale candidate i) ∧
      (∀ candidate : ν → ℝ,
        value ≤ bayesLoss K target scale prior candidate) ∧
      (∀ i, rowLoss K target scale action i ≤ value) ∧
      bayesLoss K target scale prior action = value ∧
      ∀ v x,
        columnLoss K target scale prior v (action v) ≤
          columnLoss K target scale prior v x := by
  classical
  have hindices : (Finset.univ : Finset ι).Nonempty :=
    Finset.univ_nonempty
  rcases kernelMinimaxValue_exists K target scale hK hscale
      Finset.univ hindices with
    ⟨value, hvalueLower, optimal, hoptimalEq⟩
  have hlower : ∀ candidate : ν → ℝ,
      ∃ i, value ≤ rowLoss K target scale candidate i := by
    intro candidate
    obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup' hindices
      (fun j => rowLoss K target scale candidate j)
    refine ⟨i, ?_⟩
    have h := hvalueLower candidate
    unfold worstLoss at h
    rw [hsup] at h
    exact h
  have hattain : ∃ candidate : ν → ℝ,
      ∀ i, rowLoss K target scale candidate i ≤ value := by
    refine ⟨optimal, ?_⟩
    intro i
    have hi := Finset.le_sup'
      (fun j => rowLoss K target scale optimal j)
      (Finset.mem_univ i)
    unfold worstLoss at hoptimalEq
    rw [hoptimalEq] at hi
    exact hi
  rcases kernelFiniteMinimax_certificate
      K target scale value hK hscale hlower hattain with
    ⟨prior, hprior, hbayesLower, action, hrowUpper, hbayesEq⟩
  have hglobal : ∀ candidate,
      bayesLoss K target scale prior action ≤
        bayesLoss K target scale prior candidate := by
    intro candidate
    rw [hbayesEq]
    exact hbayesLower candidate
  refine ⟨value, prior, action, hprior, hlower, hbayesLower,
    hrowUpper, hbayesEq, ?_⟩
  exact bayesMinimizer_columnMinimizer
    K target scale prior action hglobal

end POM
