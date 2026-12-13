import PerfisMinimax.LeisBinomiais

namespace PerfisMinimax

/-!
Necessidade geométrica universal para representações convexas finitas.

O arquivo não pressupõe estrelas, grafos, hipergrafos nem blocos extremais.
Uma representação é dada por coeficientes não negativos, uma perda por
histórico com valores não negativos e ações num espaço vetorial real de
dimensão finita. Subgradientes balanceados em minimizadores de Bayes fornecem
decomposições de Carathéodory. A dupla contagem de subconjuntos converte essas
decomposições na restrição binomial de dimensão.
-/

/-- Perda de uma linha numa representação convexa abstrata e separável por
saídas. O coeficiente pode incorporar a massa do kernel e a escala. -/
noncomputable def convexRepresentationRowLoss
    {ι ν E : Type*} [Fintype ν]
    (coefficient : ι → ν → ℝ) (loss : ι → E → ℝ)
    (action : ν → E) (i : ι) : ℝ :=
  ∑ v, coefficient i v * loss i (action v)

/-- Um peso não negativo que não pertence ao seu suporte positivo é zero. -/
theorem nonnegative_eq_zero_of_not_mem_positiveSupport
    {ι : Type*} [Fintype ι] (weight : ι → ℝ)
    (hnonnegative : ∀ i, 0 ≤ weight i) {i : ι}
    (hi : i ∉ positiveSupport weight) :
    weight i = 0 := by
  classical
  have hnotPositive : ¬ 0 < weight i := by
    simpa [positiveSupport] using hi
  exact le_antisymm (le_of_not_gt hnotPositive) (hnonnegative i)

/-- As componentes de uma decomposição que são inteiramente suportadas numa
subfamília fornecem uma cota inferior para o objetivo restrito a essa
subfamília. O lema preserva multiplicidades da lista de componentes. -/
theorem retained_component_objective_le_restricted
    {ι E : Type*} [Fintype ι] [DecidableEq ι]
    (components : List (ι → ℝ)) (weight : ι → ℝ)
    (loss : ι → E → ℝ) (xstar x : E) (candidate : Finset ι)
    (hreconstruct : ∀ i,
      (components.map fun component => component i).sum = weight i)
    (hcomponentNonnegative : ∀ component ∈ components,
      ∀ i, 0 ≤ component i)
    (hcomponentMinimizer : ∀ component ∈ components,
      ∀ y, weightedObjective component loss xstar ≤
        weightedObjective component loss y)
    (hlossNonnegative : ∀ i y, 0 ≤ loss i y) :
    (∑ j : Fin components.length,
        if positiveSupport components[j.1] ⊆ candidate then
          weightedObjective components[j.1] loss xstar
        else 0) ≤
      ∑ i ∈ candidate, weight i * loss i x := by
  classical
  let retainedWeight : ι → ℝ := fun i =>
    ∑ j : Fin components.length,
      if positiveSupport components[j.1] ⊆ candidate then
        components[j.1] i
      else 0
  have hcomponentMember (j : Fin components.length) :
      components[j.1] ∈ components := List.get_mem components j
  have hleftToAction :
      (∑ j : Fin components.length,
          if positiveSupport components[j.1] ⊆ candidate then
            weightedObjective components[j.1] loss xstar
          else 0) ≤
        ∑ j : Fin components.length,
          if positiveSupport components[j.1] ⊆ candidate then
            weightedObjective components[j.1] loss x
          else 0 := by
    apply Finset.sum_le_sum
    intro j hj
    by_cases hsupport : positiveSupport components[j.1] ⊆ candidate
    · simp only [hsupport, if_true]
      exact hcomponentMinimizer components[j.1]
        (hcomponentMember j) x
    · simp [hsupport]
  have hactionExpand :
      (∑ j : Fin components.length,
          if positiveSupport components[j.1] ⊆ candidate then
            weightedObjective components[j.1] loss x
          else 0) =
        ∑ i, retainedWeight i * loss i x := by
    unfold weightedObjective
    calc
      (∑ j : Fin components.length,
          if positiveSupport components[j.1] ⊆ candidate then
            (∑ i, components[j.1] i * loss i x)
          else 0) =
          ∑ j : Fin components.length, ∑ i,
            (if positiveSupport components[j.1] ⊆ candidate then
              components[j.1] i else 0) * loss i x := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hsupport : positiveSupport components[j.1] ⊆ candidate
        · simp [hsupport, Finset.sum_mul]
        · simp [hsupport]
      _ = ∑ i, ∑ j : Fin components.length,
            (if positiveSupport components[j.1] ⊆ candidate then
              components[j.1] i else 0) * loss i x := by
        rw [Finset.sum_comm]
      _ = ∑ i, retainedWeight i * loss i x := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_mul]
  have hretainedNonnegative : ∀ i, 0 ≤ retainedWeight i := by
    intro i
    dsimp [retainedWeight]
    apply Finset.sum_nonneg
    intro j hj
    split_ifs
    · exact hcomponentNonnegative components[j.1]
        (hcomponentMember j) i
    · exact le_rfl
  have hretainedOutside : ∀ i, i ∉ candidate → retainedWeight i = 0 := by
    intro i hi
    dsimp [retainedWeight]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hsupport : positiveSupport components[j.1] ⊆ candidate
    · have hinotSupport : i ∉ positiveSupport components[j.1] := by
        intro hiSupport
        exact hi (hsupport hiSupport)
      rw [if_pos hsupport,
        nonnegative_eq_zero_of_not_mem_positiveSupport components[j.1]
          (hcomponentNonnegative components[j.1] (hcomponentMember j))
          hinotSupport]
    · simp [hsupport]
  have hretainedLe : ∀ i, retainedWeight i ≤ weight i := by
    intro i
    calc
      retainedWeight i ≤
          ∑ j : Fin components.length, components[j.1] i := by
        dsimp [retainedWeight]
        apply Finset.sum_le_sum
        intro j hj
        split_ifs
        · exact le_rfl
        · exact hcomponentNonnegative components[j.1]
            (hcomponentMember j) i
      _ = (components.map fun component => component i).sum := by
        simpa using Fin.sum_univ_fun_getElem components
          (fun component => component i)
      _ = weight i := hreconstruct i
  calc
    (∑ j : Fin components.length,
        if positiveSupport components[j.1] ⊆ candidate then
          weightedObjective components[j.1] loss xstar
        else 0) ≤
        ∑ j : Fin components.length,
          if positiveSupport components[j.1] ⊆ candidate then
            weightedObjective components[j.1] loss x
          else 0 := hleftToAction
    _ = ∑ i, retainedWeight i * loss i x := hactionExpand
    _ ≤ ∑ i, (if i ∈ candidate then weight i else 0) * loss i x := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hicandidate : i ∈ candidate
      · simp only [hicandidate, if_true]
        exact mul_le_mul_of_nonneg_right
          (hretainedLe i) (hlossNonnegative i x)
      · simp only [hicandidate, if_false, zero_mul]
        rw [hretainedOutside i hicandidate, zero_mul]
    _ = ∑ i ∈ candidate, weight i * loss i x := by
      simp

/-- Necessidade geométrica universal. Para qualquer representação convexa
finita no espaço de ações `E`, um certificado dual ótimo na família completa,
subgradientes balanceados em cada saída e ações que realizam uma cota `small`
em toda subfamília de tamanho `k` implicam a restrição binomial determinada
por `finrank ℝ E`.

A demonstração constrói as decomposições esparsas internamente. Portanto o
resultado não pressupõe que a representação tenha sido obtida por blocos
extremais; esses blocos são necessários somente para a direção construtiva de
realizabilidade. -/
theorem universal_convex_dimension_order_law
    {ι ν E : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (coefficient : ι → ν → ℝ) (loss : ι → E → ℝ)
    (prior : ι → ℝ) (xstar : ν → E)
    (subgradient : ι → ν → E →ₗ[ℝ] ℝ)
    (k : ℕ) (small large : ℝ)
    (hdimension : Module.finrank ℝ E + 1 ≤ k)
    (hk : k ≤ Fintype.card ι)
    (hcoefficient : ∀ i v, 0 ≤ coefficient i v)
    (hloss : ∀ i x, 0 ≤ loss i x)
    (hpriorNonnegative : ∀ i, 0 ≤ prior i)
    (hpriorSum : (∑ i, prior i) = 1)
    (hsubgradient : ∀ i v,
      IsSubgradientAt (loss i) (xstar v) (subgradient i v))
    (hbalance : ∀ v,
      (∑ i, (prior i * coefficient i v) • subgradient i v) = 0)
    (hlarge :
      (∑ v, weightedObjective
        (fun i => prior i * coefficient i v) loss (xstar v)) = large)
    (hsmall : ∀ candidate ∈
        (Finset.univ : Finset ι).powersetCard k,
      ∃ action : ν → E, ∀ i ∈ candidate,
        convexRepresentationRowLoss coefficient loss action i ≤ small) :
    (((k - 1).choose (Module.finrank ℝ E) : ℕ) /
      ((Fintype.card ι - 1).choose (Module.finrank ℝ E) : ℕ)) *
        large ≤ small := by
  classical
  let columnWeight : ν → ι → ℝ := fun v i =>
    prior i * coefficient i v
  have hcolumnNonnegative : ∀ v i, 0 ≤ columnWeight v i := by
    intro v i
    exact mul_nonneg (hpriorNonnegative i) (hcoefficient i v)
  have hdecomposition : ∀ v, ∃ components : List (ι → ℝ),
      (∀ i, (components.map fun component => component i).sum =
        columnWeight v i) ∧
      (∀ component ∈ components,
        (∀ i, 0 ≤ component i) ∧
        (positiveSupport component).card ≤ Module.finrank ℝ E + 1 ∧
        ∀ x, weightedObjective component loss (xstar v) ≤
          weightedObjective component loss x) ∧
      weightedObjective (columnWeight v) loss (xstar v) =
        (components.map fun component =>
          weightedObjective component loss (xstar v)).sum := by
    intro v
    rcases balanced_objective_decomposition_exists
        (columnWeight v) loss (xstar v) (fun i => subgradient i v)
        (hcolumnNonnegative v) (fun i => hsubgradient i v)
        (by simpa [columnWeight] using hbalance v) with
      ⟨components, hreconstruct, hproperties, _htotal, hvalue⟩
    exact ⟨components, hreconstruct, hproperties, hvalue⟩
  choose components hreconstruct hproperties hvalue using hdecomposition
  let ComponentIndex := Sigma fun v : ν => Fin (components v).length
  let componentWeight : ComponentIndex → ι → ℝ := fun a =>
    (components a.1)[a.2.1]
  let componentSupport : ComponentIndex → Finset ι := fun a =>
    positiveSupport (componentWeight a)
  let componentContribution : ComponentIndex → ℝ := fun a =>
    weightedObjective (componentWeight a) loss (xstar a.1)
  have hcomponentMember (a : ComponentIndex) :
      componentWeight a ∈ components a.1 := by
    exact List.get_mem (components a.1) a.2
  have hsupportCard : ∀ a : ComponentIndex,
      (componentSupport a).card ≤ Module.finrank ℝ E + 1 := by
    intro a
    exact (hproperties a.1 (componentWeight a)
      (hcomponentMember a)).2.1
  have hcontributionNonnegative : ∀ a : ComponentIndex,
      0 ≤ componentContribution a := by
    intro a
    unfold componentContribution weightedObjective
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg
      ((hproperties a.1 (componentWeight a)
        (hcomponentMember a)).1 i)
      (hloss i (xstar a.1))
  have hcontributionSum :
      (∑ a : ComponentIndex, componentContribution a) = large := by
    rw [Fintype.sum_sigma]
    calc
      (∑ v, ∑ j : Fin (components v).length,
          componentContribution ⟨v, j⟩) =
          ∑ v, (components v |>.map fun component =>
            weightedObjective component loss (xstar v)).sum := by
        apply Finset.sum_congr rfl
        intro v hv
        simpa [componentContribution, componentWeight] using
          Fin.sum_univ_fun_getElem (components v)
            (fun component => weightedObjective component loss (xstar v))
      _ = ∑ v, weightedObjective (columnWeight v) loss (xstar v) := by
        apply Finset.sum_congr rfl
        intro v hv
        exact (hvalue v).symm
      _ = large := by simpa [columnWeight] using hlarge
  have hrestriction : ∀ candidate ∈
      (Finset.univ : Finset ι).powersetCard k,
      (∑ a : ComponentIndex,
          if componentSupport a ⊆ candidate then
            componentContribution a else 0) ≤
        (∑ i ∈ candidate, prior i) * small := by
    intro candidate hcandidate
    obtain ⟨action, haction⟩ := hsmall candidate hcandidate
    rw [Fintype.sum_sigma]
    calc
      (∑ v, ∑ j : Fin (components v).length,
          if componentSupport ⟨v, j⟩ ⊆ candidate then
            componentContribution ⟨v, j⟩ else 0) ≤
          ∑ v, ∑ i ∈ candidate,
            columnWeight v i * loss i (action v) := by
        apply Finset.sum_le_sum
        intro v hv
        exact retained_component_objective_le_restricted
          (components v) (columnWeight v) loss (xstar v) (action v)
          candidate (hreconstruct v)
          (fun component hmember => (hproperties v component hmember).1)
          (fun component hmember => (hproperties v component hmember).2.2)
          hloss
      _ = ∑ i ∈ candidate, prior i *
          convexRepresentationRowLoss coefficient loss action i := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        unfold convexRepresentationRowLoss
        dsimp [columnWeight]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        ring
      _ ≤ ∑ i ∈ candidate, prior i * small := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (haction i hi) (hpriorNonnegative i)
      _ = (∑ i ∈ candidate, prior i) * small := by
        rw [Finset.sum_mul]
  have hsupportSubset : ∀ a : ComponentIndex,
      componentSupport a ⊆ (Finset.univ : Finset ι) := by
    intro a i hi
    exact Finset.mem_univ i
  have hpriorUniv :
      (∑ i ∈ (Finset.univ : Finset ι), prior i) = 1 := by
    simpa using hpriorSum
  simpa [Finset.card_univ] using
    bounded_support_decomposition_order_law
      (ambient := (Finset.univ : Finset ι))
      (k := k) (t := Module.finrank ℝ E + 1)
      prior componentSupport componentContribution small large
      (by omega) hdimension (by simpa using hk) hpriorUniv
      hsupportSubset hsupportCard hcontributionNonnegative
      hcontributionSum hrestriction

end PerfisMinimax
