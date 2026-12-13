import Mathlib

namespace PerfisMinimax

/-!
Núcleo finito compilado da consolidação estrutural. O primeiro teorema
extrai, por Carathéodory, uma combinação balanceada esparsa de qualquer
combinação balanceada positiva. Os teoremas seguintes verificam a
decomposição do objetivo, o refinamento local e a rigidez da igualdade.
-/

/-- Suporte estritamente positivo de um vetor de pesos finito. -/
noncomputable def positiveSupport {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => 0 < weight i

/-- Toda combinação positiva e balanceada em um espaço real de dimensão
finita contém uma combinação balanceada normalizada apoiada em no máximo
`finrank + 1` dos vetores originalmente ativos. Este é o passo esparso de
Carathéodory usado na decomposição balanceada. -/
theorem sparse_balanced_combination_exists {ι E : Type*}
    [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (weight : ι → ℝ) (vector : ι → E)
    (hnonnegative : ∀ i, 0 ≤ weight i)
    (htotal : 0 < ∑ i, weight i)
    (hbalance : (∑ i, weight i • vector i) = 0) :
    ∃ support : Finset E, ∃ pick : support → ι,
      ∃ coefficient : support → ℝ,
        support.card ≤ Module.finrank ℝ E + 1 ∧
        (∀ a, 0 < weight (pick a)) ∧
        (∀ a, vector (pick a) = a.1) ∧
        (∀ a, 0 ≤ coefficient a) ∧
        (∑ a, coefficient a) = 1 ∧
        (∑ a, coefficient a • vector (pick a)) = 0 := by
  classical
  let active : Finset ι := positiveSupport weight
  let total : ℝ := ∑ i, weight i
  have houtside : ∀ i, i ∉ active → weight i = 0 := by
    intro i hi
    have hnotPositive : ¬ 0 < weight i := by
      simpa [active, positiveSupport] using hi
    exact le_antisymm (le_of_not_gt hnotPositive) (hnonnegative i)
  have hactiveSum : (∑ i ∈ active, weight i) = total := by
    dsimp [total]
    apply Finset.sum_subset (by simp)
    intro i hi hiActive
    exact houtside i hiActive
  have hactiveBalance : (∑ i ∈ active, weight i • vector i) = 0 := by
    calc
      (∑ i ∈ active, weight i • vector i) =
          ∑ i, weight i • vector i := by
        apply Finset.sum_subset (by simp)
        intro i hi hiActive
        rw [houtside i hiActive, zero_smul]
      _ = 0 := hbalance
  let points : Set E := vector '' (active : Set ι)
  have hzeroHull : (0 : E) ∈ convexHull ℝ points := by
    apply mem_convexHull_of_exists_fintype
      (ι := active)
      (fun i => weight i / total) (fun i => vector i)
    · intro i
      exact div_nonneg (hnonnegative i) htotal.le
    · calc
        (∑ i : active, weight i / total) =
            (∑ i ∈ active, weight i) / total := by
              rw [← Finset.sum_div]
              simpa only [Finset.univ_eq_attach, Finset.sum_attach]
        _ = 1 := by rw [hactiveSum]; exact div_self (ne_of_gt htotal)
    · intro i
      exact ⟨i, i.property, rfl⟩
    · calc
        (∑ i : active, (weight i / total) • vector i) =
            (total⁻¹ : ℝ) •
              (∑ i ∈ active, weight i • vector i) := by
                rw [Finset.smul_sum]
                simp_rw [← Finset.sum_attach active]
                apply Finset.sum_congr rfl
                intro i hi
                rw [div_eq_mul_inv, mul_comm, mul_smul]
        _ = 0 := by rw [hactiveBalance, smul_zero]
  let support : Finset E :=
    Caratheodory.minCardFinsetOfMemConvexHull hzeroHull
  have hsupportSubset : (support : Set E) ⊆ points := by
    exact Caratheodory.minCardFinsetOfMemConvexHull_subseteq hzeroHull
  have hsupportAffine :
      AffineIndependent ℝ ((↑) : support → E) := by
    exact Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hzeroHull
  have hzeroSupport : (0 : E) ∈ convexHull ℝ (support : Set E) := by
    exact Caratheodory.mem_minCardFinsetOfMemConvexHull hzeroHull
  have hpreimage : ∀ a : support,
      ∃ i : ι, i ∈ active ∧ vector i = a.1 := by
    intro a
    rcases hsupportSubset a.property with ⟨i, hi, hvector⟩
    exact ⟨i, hi, hvector⟩
  choose pick hpickActive hpickVector using hpreimage
  rcases (Finset.mem_convexHull' (R := ℝ)).mp hzeroSupport with
    ⟨rawCoefficient, hrawNonnegative, hrawSum, hrawBalance⟩
  let coefficient : support → ℝ := fun a => rawCoefficient a.1
  refine ⟨support, pick, coefficient, ?_, ?_, hpickVector, ?_, ?_, ?_⟩
  · calc
      support.card = Fintype.card support := by simp
      _ ≤ Module.finrank ℝ
          (vectorSpan ℝ (Set.range ((↑) : support → E))) + 1 :=
        hsupportAffine.card_le_finrank_succ
      _ ≤ Module.finrank ℝ E + 1 :=
        Nat.add_le_add_right (Submodule.finrank_le _) 1
  · intro a
    simpa [active, positiveSupport] using hpickActive a
  · intro a
    exact hrawNonnegative a.1 a.property
  · dsimp [coefficient]
    simpa only [Finset.univ_eq_attach, Finset.sum_attach] using hrawSum
  · dsimp [coefficient]
    simp_rw [hpickVector]
    calc
      (∑ a : support, rawCoefficient a.1 • a.1) =
          ∑ y ∈ support, rawCoefficient y • y :=
        (Finset.sum_subtype support (fun _ => Iff.rfl)
          (fun y => rawCoefficient y • y)).symm
      _ = 0 := hrawBalance

/-- Transporta uma combinação indexada por um suporte geométrico de volta
ao conjunto original de índices. Coeficientes de índices repetidos são
somados. -/
noncomputable def liftSparseCoefficient {ι E : Type*}
    {support : Finset E} (pick : support → ι)
    (coefficient : support → ℝ) (i : ι) : ℝ := by
  classical
  exact ∑ a, if pick a = i then coefficient a else 0

/-- Forma indexada do passo esparso: existe um vetor de pesos normalizado,
balanceado, com suporte contido no suporte positivo original e cardinal no
máximo igual à dimensão mais um. -/
theorem sparse_normalized_balance_exists {ι E : Type*}
    [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (weight : ι → ℝ) (vector : ι → E)
    (hnonnegative : ∀ i, 0 ≤ weight i)
    (htotal : 0 < ∑ i, weight i)
    (hbalance : (∑ i, weight i • vector i) = 0) :
    ∃ normalized : ι → ℝ,
      (∀ i, 0 ≤ normalized i) ∧
      (∑ i, normalized i) = 1 ∧
      (∑ i, normalized i • vector i) = 0 ∧
      positiveSupport normalized ⊆ positiveSupport weight ∧
      (positiveSupport normalized).card ≤ Module.finrank ℝ E + 1 := by
  classical
  rcases sparse_balanced_combination_exists
      weight vector hnonnegative htotal hbalance with
    ⟨support, pick, coefficient, hcard, hpickActive,
      hpickVector, hcoefficient, hsum, hbalanced⟩
  let normalized : ι → ℝ :=
    liftSparseCoefficient pick coefficient
  have hnonnegativeNormalized : ∀ i, 0 ≤ normalized i := by
    intro i
    dsimp [normalized, liftSparseCoefficient]
    exact Finset.sum_nonneg fun a _ => by
      split_ifs
      · exact hcoefficient a
      · exact le_rfl
  have hsumNormalized : (∑ i, normalized i) = 1 := by
    calc
      (∑ i, normalized i) =
          ∑ a, ∑ i, if pick a = i then coefficient a else 0 := by
        dsimp [normalized, liftSparseCoefficient]
        rw [Finset.sum_comm]
      _ = ∑ a, coefficient a := by simp
      _ = 1 := hsum
  have hbalanceNormalized :
      (∑ i, normalized i • vector i) = 0 := by
    calc
      (∑ i, normalized i • vector i) =
          ∑ i, ∑ a,
            (if pick a = i then coefficient a else 0) • vector i := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [normalized, liftSparseCoefficient]
        rw [Finset.sum_smul]
      _ = ∑ a, ∑ i,
            (if pick a = i then coefficient a else 0) • vector i := by
        rw [Finset.sum_comm]
      _ = ∑ a, coefficient a • vector (pick a) := by simp
      _ = 0 := hbalanced
  have hsupportImage :
      positiveSupport normalized ⊆ Finset.univ.image pick := by
    intro i hi
    have hpositive : 0 < normalized i := by
      simpa [positiveSupport] using hi
    by_contra hnotImage
    have hne : ∀ a, pick a ≠ i := by
      simpa using hnotImage
    have hzero : normalized i = 0 := by
      simp [normalized, liftSparseCoefficient, hne]
    linarith
  have hsupportOriginal :
      positiveSupport normalized ⊆ positiveSupport weight := by
    intro i hi
    have himage := hsupportImage hi
    rcases Finset.mem_image.mp himage with ⟨a, ha, hai⟩
    subst i
    simpa [positiveSupport] using hpickActive a
  refine ⟨normalized, hnonnegativeNormalized, hsumNormalized,
    hbalanceNormalized, hsupportOriginal, ?_⟩
  calc
    (positiveSupport normalized).card ≤
        (Finset.univ.image pick).card :=
      Finset.card_le_card hsupportImage
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = support.card := by simp
    _ ≤ Module.finrank ℝ E + 1 := hcard

/-- Passo de descida da decomposição balanceada. De um peso balanceado não
nulo extrai uma parcela balanceada esparsa; o resto permanece não negativo
e balanceado e perde ao menos um índice de seu suporte positivo. -/
theorem sparse_balanced_peel_exists {ι E : Type*}
    [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (weight : ι → ℝ) (vector : ι → E)
    (hnonnegative : ∀ i, 0 ≤ weight i)
    (htotal : 0 < ∑ i, weight i)
    (hbalance : (∑ i, weight i • vector i) = 0) :
    ∃ component remainder : ι → ℝ,
      (∀ i, weight i = component i + remainder i) ∧
      (∀ i, 0 ≤ component i) ∧
      (∀ i, 0 ≤ remainder i) ∧
      (∑ i, component i • vector i) = 0 ∧
      (∑ i, remainder i • vector i) = 0 ∧
      (positiveSupport component).card ≤ Module.finrank ℝ E + 1 ∧
      positiveSupport remainder ⊂ positiveSupport weight := by
  classical
  rcases sparse_normalized_balance_exists
      weight vector hnonnegative htotal hbalance with
    ⟨normalized, hnormalizedNonnegative, hnormalizedSum,
      hnormalizedBalance, hnormalizedSupport, hnormalizedCard⟩
  have hnormalizedSumPositive : 0 < ∑ i, normalized i := by
    rw [hnormalizedSum]
    norm_num
  have hnormalizedPositive : (0 : ι → ℝ) < normalized :=
    (Fintype.sum_pos_iff_of_nonneg hnormalizedNonnegative).mp
      hnormalizedSumPositive
  obtain ⟨positiveIndex, hpositiveIndex⟩ :=
    (Pi.lt_def.mp hnormalizedPositive).2
  have hnormalizedSupportNonempty :
      (positiveSupport normalized).Nonempty := by
    refine ⟨positiveIndex, ?_⟩
    simpa [positiveSupport] using hpositiveIndex
  let ratio : ι → ℝ := fun i => weight i / normalized i
  let epsilon : ℝ :=
    (positiveSupport normalized).inf'
      hnormalizedSupportNonempty ratio
  obtain ⟨minimumIndex, hminimumSupport, hminimumRatio⟩ :=
    Finset.exists_mem_eq_inf' hnormalizedSupportNonempty ratio
  have hminimumNormalized : 0 < normalized minimumIndex := by
    simpa [positiveSupport] using hminimumSupport
  have hminimumWeight : 0 < weight minimumIndex := by
    have := hnormalizedSupport hminimumSupport
    simpa [positiveSupport] using this
  have hepsilonPositive : 0 < epsilon := by
    dsimp [epsilon]
    rw [hminimumRatio]
    exact div_pos hminimumWeight hminimumNormalized
  have hepsilonLe : ∀ i, epsilon * normalized i ≤ weight i := by
    intro i
    by_cases hi : 0 < normalized i
    · have hiSupport : i ∈ positiveSupport normalized := by
        simpa [positiveSupport] using hi
      have hratio : epsilon ≤ weight i / normalized i := by
        exact Finset.inf'_le ratio hiSupport
      exact (le_div_iff₀ hi).mp hratio
    · have hzero : normalized i = 0 :=
        le_antisymm (le_of_not_gt hi) (hnormalizedNonnegative i)
      simp [hzero, hnonnegative i]
  let component : ι → ℝ := fun i => epsilon * normalized i
  let remainder : ι → ℝ := fun i => weight i - component i
  have hcomponentNonnegative : ∀ i, 0 ≤ component i := by
    intro i
    exact mul_nonneg hepsilonPositive.le (hnormalizedNonnegative i)
  have hremainderNonnegative : ∀ i, 0 ≤ remainder i := by
    intro i
    exact sub_nonneg.mpr (hepsilonLe i)
  have hcomponentBalance :
      (∑ i, component i • vector i) = 0 := by
    calc
      (∑ i, component i • vector i) =
          epsilon • (∑ i, normalized i • vector i) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp [component, mul_smul]
      _ = 0 := by rw [hnormalizedBalance, smul_zero]
  have hremainderBalance :
      (∑ i, remainder i • vector i) = 0 := by
    calc
      (∑ i, remainder i • vector i) =
          (∑ i, weight i • vector i) -
            ∑ i, component i • vector i := by
        simp_rw [remainder, sub_smul, Finset.sum_sub_distrib]
      _ = 0 := by rw [hbalance, hcomponentBalance, sub_zero]
  have hcomponentSupport :
      positiveSupport component = positiveSupport normalized := by
    ext i
    simp only [positiveSupport, Finset.mem_filter, Finset.mem_univ,
      true_and]
    dsimp [component]
    exact mul_pos_iff_of_pos_left hepsilonPositive
  have hremainderSubset :
      positiveSupport remainder ⊆ positiveSupport weight := by
    intro i hi
    have hri : 0 < remainder i := by
      simpa [positiveSupport] using hi
    have hci := hcomponentNonnegative i
    have hdecomp : weight i = component i + remainder i := by
      dsimp [remainder]
      ring
    have hwi : 0 < weight i := by linarith
    simpa [positiveSupport] using hwi
  have hminimumComponent : component minimumIndex = weight minimumIndex := by
    dsimp [component, epsilon]
    rw [hminimumRatio]
    dsimp [ratio]
    field_simp [ne_of_gt hminimumNormalized]
  have hminimumNotRemainder :
      minimumIndex ∉ positiveSupport remainder := by
    have hzero : remainder minimumIndex = 0 := by
      simp [remainder, hminimumComponent]
    simp [positiveSupport, hzero]
  have hminimumInWeight :
      minimumIndex ∈ positiveSupport weight := by
    simpa [positiveSupport] using hminimumWeight
  refine ⟨component, remainder, ?_, hcomponentNonnegative,
    hremainderNonnegative, hcomponentBalance, hremainderBalance, ?_, ?_⟩
  · intro i
    dsimp [remainder]
    ring
  · rw [hcomponentSupport]
    exact hnormalizedCard
  · exact Finset.ssubset_iff_subset_ne.mpr
      ⟨hremainderSubset, fun heq =>
        hminimumNotRemainder (heq.symm ▸ hminimumInWeight)⟩

/-- Decomposição balanceada finita completa. Todo vetor de pesos não
negativo e balanceado é soma exata de uma lista de vetores não negativos,
balanceados e com suporte de cardinal no máximo `finrank + 1`. -/
theorem balanced_weight_decomposition_exists {ι E : Type*}
    [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (weight : ι → ℝ) (vector : ι → E)
    (hnonnegative : ∀ i, 0 ≤ weight i)
    (hbalance : (∑ i, weight i • vector i) = 0) :
    ∃ components : List (ι → ℝ),
      (∀ i, (components.map fun component => component i).sum = weight i) ∧
      ∀ component ∈ components,
        (∀ i, 0 ≤ component i) ∧
        (∑ i, component i • vector i) = 0 ∧
        (positiveSupport component).card ≤ Module.finrank ℝ E + 1 := by
  classical
  generalize hmeasure : (positiveSupport weight).card = measure
  induction measure using Nat.strong_induction_on generalizing weight with
  | h measure ih =>
      by_cases htotal : 0 < ∑ i, weight i
      · rcases sparse_balanced_peel_exists
            weight vector hnonnegative htotal hbalance with
          ⟨component, remainder, hdecompose, hcomponentNonnegative,
            hremainderNonnegative, hcomponentBalance, hremainderBalance,
            hcomponentCard, hremainderStrict⟩
        have hremainderCard :
            (positiveSupport remainder).card < measure := by
          rw [← hmeasure]
          exact Finset.card_lt_card hremainderStrict
        rcases ih (positiveSupport remainder).card hremainderCard
            remainder hremainderNonnegative hremainderBalance rfl with
          ⟨components, hreconstruct, hcomponents⟩
        refine ⟨component :: components, ?_, ?_⟩
        · intro i
          simp only [List.map_cons, List.sum_cons]
          rw [hreconstruct i]
          exact (hdecompose i).symm
        · intro candidate hcandidate
          simp only [List.mem_cons] at hcandidate
          rcases hcandidate with rfl | hcandidate
          · exact ⟨hcomponentNonnegative,
              hcomponentBalance, hcomponentCard⟩
          · exact hcomponents candidate hcandidate
      · have hsumNonnegative : 0 ≤ ∑ i, weight i :=
          Finset.sum_nonneg fun i _ => hnonnegative i
        have hsumZero : (∑ i, weight i) = 0 :=
          le_antisymm (le_of_not_gt htotal) hsumNonnegative
        have hweightZero : ∀ i, weight i = 0 := by
          intro i
          have hsingle : weight i ≤ ∑ j, weight j :=
            Finset.single_le_sum
              (fun j _ => hnonnegative j) (Finset.mem_univ i)
          rw [hsumZero] at hsingle
          exact le_antisymm hsingle (hnonnegative i)
        refine ⟨[], ?_, ?_⟩
        · intro i
          simp [hweightZero i]
        · simp

/-- Objetivo ponderado associado a uma família finita de perdas. -/
noncomputable def weightedObjective {ι X : Type*} [Fintype ι]
    (weight : ι → ℝ) (loss : ι → X → ℝ) (x : X) : ℝ :=
  ∑ i, weight i * loss i x

/-- Um funcional linear é um subgradiente global de `loss` em `xstar`
quando sua função afim de suporte fica abaixo da perda em todo ponto. -/
def IsSubgradientAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (loss : E → ℝ) (xstar : E) (subgradient : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ x, loss xstar + subgradient (x - xstar) ≤ loss x

/-- Uma lista de pesos reconstrói exatamente o objetivo ponderado quando
reconstrói os pesos coordenada a coordenada. -/
theorem weightedObjective_list_decomposition {ι X : Type*} [Fintype ι]
    (components : List (ι → ℝ)) (loss : ι → X → ℝ) (x : X) :
    weightedObjective
        (fun i => (components.map fun component => component i).sum)
        loss x =
      (components.map fun component =>
        weightedObjective component loss x).sum := by
  classical
  induction components with
  | nil => simp [weightedObjective]
  | cons component components ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [show weightedObjective
          (fun i => component i +
            (components.map fun candidate => candidate i).sum)
          loss x =
          weightedObjective component loss x +
            weightedObjective
              (fun i =>
                (components.map fun candidate => candidate i).sum)
              loss x by
        unfold weightedObjective
        simp_rw [add_mul, Finset.sum_add_distrib]]
      rw [ih]

/-- Forma certificada completa do teorema de decomposição balanceada. Se
subgradientes das perdas no minimizador comum estão balanceados pelos pesos,
os pesos admitem uma decomposição esparsa exata; cada parcela conserva o
mesmo minimizador, e o valor ótimo total é a soma dos valores das parcelas. -/
theorem balanced_objective_decomposition_exists {ι E : Type*}
    [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (weight : ι → ℝ) (loss : ι → E → ℝ) (xstar : E)
    (subgradient : ι → E →ₗ[ℝ] ℝ)
    (hnonnegative : ∀ i, 0 ≤ weight i)
    (hsubgradient : ∀ i, IsSubgradientAt (loss i) xstar (subgradient i))
    (hbalance : (∑ i, weight i • subgradient i) = 0) :
    ∃ components : List (ι → ℝ),
      (∀ i, (components.map fun component => component i).sum = weight i) ∧
      (∀ component ∈ components,
        (∀ i, 0 ≤ component i) ∧
        (positiveSupport component).card ≤ Module.finrank ℝ E + 1 ∧
        ∀ x, weightedObjective component loss xstar ≤
          weightedObjective component loss x) ∧
      (∀ x, weightedObjective weight loss xstar ≤
        weightedObjective weight loss x) ∧
      weightedObjective weight loss xstar =
        (components.map fun component =>
          weightedObjective component loss xstar).sum := by
  classical
  rcases balanced_weight_decomposition_exists
      weight subgradient hnonnegative hbalance with
    ⟨components, hreconstruct, hcomponents⟩
  have commonMinimizer (component : ι → ℝ)
      (hcomponentNonnegative : ∀ i, 0 ≤ component i)
      (hcomponentBalance :
        (∑ i, component i • subgradient i) = 0) :
      ∀ x, weightedObjective component loss xstar ≤
        weightedObjective component loss x := by
    intro x
    have hslope :
        (∑ i, component i * subgradient i (x - xstar)) = 0 := by
      have happ := congrArg
        (fun functional : E →ₗ[ℝ] ℝ => functional (x - xstar))
        hcomponentBalance
      simpa using happ
    calc
      weightedObjective component loss xstar =
          ∑ i, component i *
            (loss i xstar + subgradient i (x - xstar)) := by
        unfold weightedObjective
        simp_rw [mul_add, Finset.sum_add_distrib, hslope, add_zero]
      _ ≤ ∑ i, component i * loss i x := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (hsubgradient i x) (hcomponentNonnegative i)
      _ = weightedObjective component loss x := rfl
  have hcomponentMinimizers : ∀ component ∈ components,
      (∀ i, 0 ≤ component i) ∧
      (positiveSupport component).card ≤ Module.finrank ℝ E + 1 ∧
      ∀ x, weightedObjective component loss xstar ≤
        weightedObjective component loss x := by
    intro component hmember
    rcases hcomponents component hmember with
      ⟨hcomponentNonnegative, hcomponentBalance, hcomponentCard⟩
    refine ⟨hcomponentNonnegative, ?_,
      commonMinimizer component hcomponentNonnegative hcomponentBalance⟩
    simpa [Module.Dual, Subspace.dual_finrank_eq] using hcomponentCard
  have htotalMinimizer : ∀ x,
      weightedObjective weight loss xstar ≤
        weightedObjective weight loss x :=
    commonMinimizer weight hnonnegative hbalance
  have hvalue : weightedObjective weight loss xstar =
      (components.map fun component =>
        weightedObjective component loss xstar).sum := by
    calc
      weightedObjective weight loss xstar =
          weightedObjective
            (fun i =>
              (components.map fun component => component i).sum)
            loss xstar := by
        apply congrArg (fun current => weightedObjective current loss xstar)
        funext i
        exact (hreconstruct i).symm
      _ = (components.map fun component =>
          weightedObjective component loss xstar).sum :=
        weightedObjective_list_decomposition components loss xstar
  exact ⟨components, hreconstruct, hcomponentMinimizers,
    htotalMinimizer, hvalue⟩

noncomputable def componentObjective {α ι X : Type*}
    [Fintype ι] (weight : α → ι → ℝ) (loss : ι → X → ℝ)
    (a : α) (x : X) : ℝ :=
  ∑ i, weight a i * loss i x

noncomputable def totalObjective {α ι X : Type*}
    [Fintype α] [Fintype ι] (weight : α → ι → ℝ)
    (loss : ι → X → ℝ) (x : X) : ℝ :=
  ∑ i, (∑ a, weight a i) * loss i x

/-- Se todas as componentes possuem um minimizador comum, sua soma possui o
mesmo minimizador e o valor total é a soma exata dos valores componentes. -/
theorem commonMinimizer_decomposition {α ι X : Type*}
    [Fintype α] [Fintype ι]
    (weight : α → ι → ℝ) (loss : ι → X → ℝ) (xstar : X)
    (hmin : ∀ a x,
      componentObjective weight loss a xstar ≤
        componentObjective weight loss a x) :
    (∀ x, totalObjective weight loss xstar ≤ totalObjective weight loss x) ∧
      totalObjective weight loss xstar =
        ∑ a, componentObjective weight loss a xstar := by
  classical
  have hdecomp (x : X) :
      totalObjective weight loss x =
        ∑ a, componentObjective weight loss a x := by
    unfold totalObjective componentObjective
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  constructor
  · intro x
    rw [hdecomp xstar, hdecomp x]
    exact Finset.sum_le_sum fun a ha => hmin a x
  · exact hdecomp xstar

/-- Refinar coeficientes saída por saída nunca enfraquece a cota obtida com
um único coeficiente ambiente. -/
theorem localCoefficient_refines_ambient {ι : Type*} [Fintype ι]
    (contribution coefficient : ι → ℝ) (ambient : ℝ)
    (hc : ∀ i, 0 ≤ contribution i)
    (hcoef : ∀ i, ambient ≤ coefficient i) :
    ambient * ∑ i, contribution i ≤
      ∑ i, coefficient i * contribution i := by
  calc
    ambient * ∑ i, contribution i =
        ∑ i, ambient * contribution i := by rw [Finset.mul_sum]
    _ ≤ ∑ i, coefficient i * contribution i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hcoef i) (hc i)

/-- Se a cota ponderada refinada coincide com a cota ambiente, todo termo de
contribuição positiva deve usar exatamente o coeficiente ambiente. -/
theorem rigidity_of_sharp_weighted_bound {ι : Type*} [Fintype ι]
    (contribution coefficient : ι → ℝ) (ambient : ℝ)
    (hc : ∀ i, 0 ≤ contribution i)
    (hcoef : ∀ i, ambient ≤ coefficient i)
    (heq : (∑ i, coefficient i * contribution i) =
      ambient * ∑ i, contribution i) :
    ∀ i, 0 < contribution i → coefficient i = ambient := by
  classical
  intro i hi
  by_contra hne
  have hstricti : ambient * contribution i < coefficient i * contribution i := by
    apply mul_lt_mul_of_pos_right _ hi
    exact lt_of_le_of_ne (hcoef i) (Ne.symm hne)
  have hstrict :
      (∑ j, ambient * contribution j) <
        ∑ j, coefficient j * contribution j := by
    apply Finset.sum_lt_sum
    · intro j hj
      exact mul_le_mul_of_nonneg_right (hcoef j) (hc j)
    · exact ⟨i, Finset.mem_univ i, hstricti⟩
  rw [← Finset.mul_sum, heq] at hstrict
  exact (lt_irrefl _ hstrict)

/-- Forma algébrica usada para converter a razão binomial consecutiva na
desigualdade de realizabilidade por dimensão mínima. -/
theorem normalized_ratio_iff (q qnext a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    q / a ≥ qnext / b ↔ a * qnext ≤ b * q := by
  rw [ge_iff_le, div_le_div_iff₀ hb ha]
  constructor <;> intro h <;> nlinarith

/-- Lema de envelope: limites inferiores que nunca excedem o perfil e que o
atingem coordenada a coordenada têm máximo exatamente igual ao perfil. -/
theorem finiteEnvelope_exact {κ γ : Type*}
    [Fintype κ] [Fintype γ] [Nonempty γ] [LinearOrder ℝ]
    (profile : κ → ℝ) (candidate : γ → κ → ℝ)
    (hle : ∀ g k, candidate g k ≤ profile k)
    (hattain : ∀ k, ∃ g, candidate g k = profile k) :
    ∀ k, (Finset.univ.sup' Finset.univ_nonempty fun g => candidate g k) =
      profile k := by
  classical
  intro k
  apply le_antisymm
  · apply Finset.sup'_le Finset.univ_nonempty
    intro g hg
    exact hle g k
  · obtain ⟨g, hg⟩ := hattain k
    rw [← hg]
    exact Finset.le_sup' (fun g => candidate g k) (Finset.mem_univ g)

/-- Aritmética racional das nove classes de subconjuntos da construção de
cinco históricos. -/
theorem fiveHistory_density_table :
    (1 : ℚ) = 1 ∧
    (2 / 4 : ℚ) = 1 / 2 ∧
    (6 / 6 : ℚ) = 1 ∧
    (6 / 3 : ℚ) = 2 ∧
    (6 / 5 : ℚ) = 6 / 5 ∧
    (10 / 7 : ℚ) = 10 / 7 ∧
    (12 / 6 : ℚ) = 2 ∧
    (16 / 8 : ℚ) = 2 ∧
    (24 / 9 : ℚ) = 8 / 3 := by
  norm_num

end PerfisMinimax
