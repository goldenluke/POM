import PerfisMinimax.RepresentacaoGrafica
import POM.MinimaxFinito

namespace PerfisMinimax

/-!
Ponte entre grafos ponderados e kernels estocásticos pareados. As saídas são
as arestas compartilhadas e uma saída privada por vértice.
-/

/-- Alfabeto do kernel gráfico: uma saída por aresta e uma saída privada por
vértice. -/
abbrev GraphOutput {ι : Type*} (edges : Finset (ι × ι)) := Sum edges ι

/-- Massa compartilhada associada a uma aresta. -/
noncomputable def graphEdgeMass {ι : Type*}
    (target : ι → ℝ) (coefficient : ℝ) (edge : ι × ι) : ℝ :=
  coefficient / |target edge.1 - target edge.2|

/-- Massa compartilhada total incidente em um vértice. -/
noncomputable def graphIncidentMass {ι : Type*} [DecidableEq ι]
    (edges : Finset (ι × ι)) (target : ι → ℝ) (coefficient : ℝ)
    (i : ι) : ℝ :=
  ∑ edge : edges,
    if i = edge.val.1 then graphEdgeMass target coefficient edge.val
    else if i = edge.val.2 then graphEdgeMass target coefficient edge.val
    else 0

/-- Kernel pareado associado ao grafo. -/
noncomputable def graphKernel {ι : Type*} [DecidableEq ι]
    (edges : Finset (ι × ι)) (target : ι → ℝ) (coefficient : ℝ) :
    ι → GraphOutput edges → ℝ :=
  fun i output => match output with
  | Sum.inl edge =>
      if i = edge.val.1 then graphEdgeMass target coefficient edge.val
      else if i = edge.val.2 then graphEdgeMass target coefficient edge.val
      else 0
  | Sum.inr privateVertex =>
      if i = privateVertex then
        1 - graphIncidentMass edges target coefficient i
      else 0

/-- As massas compartilhadas são não negativas quando o coeficiente é. -/
theorem graphEdgeMass_nonneg {ι : Type*}
    (target : ι → ℝ) (coefficient : ℝ) (edge : ι × ι)
    (hcoefficient : 0 ≤ coefficient) :
    0 ≤ graphEdgeMass target coefficient edge := by
  exact div_nonneg hcoefficient (abs_nonneg _)

/-- Limite inferior exato para uma soma de duas distâncias absolutas. -/
theorem twoPointAbsolute_lower (a b u v x : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b * |u - v| ≤ a * |x - u| + b * |x - v| := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    have htriangle : |u - v| ≤ |x - u| + |x - v| := by
      calc
        |u - v| ≤ |u - x| + |x - v| := abs_sub_le u x v
        _ = |x - u| + |x - v| := by rw [abs_sub_comm u x]
    calc
      a * |u - v| ≤ a * (|x - u| + |x - v|) :=
        mul_le_mul_of_nonneg_left htriangle ha
      _ = a * |x - u| + a * |x - v| := by ring
      _ ≤ a * |x - u| + b * |x - v| := by
        exact add_le_add_left
          (mul_le_mul_of_nonneg_right hab (abs_nonneg _)) _
  · rw [min_eq_right hba]
    have htriangle : |u - v| ≤ |x - u| + |x - v| := by
      calc
        |u - v| ≤ |u - x| + |x - v| := abs_sub_le u x v
        _ = |x - u| + |x - v| := by rw [abs_sub_comm u x]
    calc
      b * |u - v| ≤ b * (|x - u| + |x - v|) :=
        mul_le_mul_of_nonneg_left htriangle hb
      _ = b * |x - u| + b * |x - v| := by ring
      _ ≤ a * |x - u| + b * |x - v| := by
        exact add_le_add_right
          (mul_le_mul_of_nonneg_right hba (abs_nonneg _)) _

/-- Uma das duas extremidades atinge o limite inferior anterior. -/
theorem twoPointAbsolute_attained (a b u v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ x, a * |x - u| + b * |x - v| = min a b * |u - v| := by
  rcases le_total a b with hab | hba
  · refine ⟨v, ?_⟩
    rw [min_eq_left hab]
    simp [abs_sub_comm]
  · refine ⟨u, ?_⟩
    rw [min_eq_right hba]
    simp

/-- Sob a condição de capacidade incidente, a construção gráfica é um
kernel estocástico. -/
theorem graphKernel_isKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (target : ι → ℝ) (coefficient : ℝ)
    (hcoefficient : 0 ≤ coefficient)
    (hcapacity : ∀ i,
      graphIncidentMass edges target coefficient i ≤ 1) :
    POM.IsKernel (graphKernel edges target coefficient) := by
  classical
  constructor
  · intro i output
    cases output with
    | inl edge =>
        simp only [graphKernel]
        split_ifs
        · exact graphEdgeMass_nonneg target coefficient edge.val hcoefficient
        · exact graphEdgeMass_nonneg target coefficient edge.val hcoefficient
        · exact le_rfl
    | inr privateVertex =>
        simp only [graphKernel]
        split_ifs
        · exact sub_nonneg.mpr (hcapacity i)
        · exact le_rfl
  · intro i
    rw [Fintype.sum_sum_type]
    change graphIncidentMass edges target coefficient i +
      (∑ privateVertex, if i = privateVertex then
        1 - graphIncidentMass edges target coefficient i else 0) = 1
    simp [eq_comm]

/-- Soma de dois indicadores concentrados em índices distintos. -/
theorem sum_two_eq_indicators {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (f g : ι → ℝ) (hab : a ≠ b) :
    (∑ i, if i = a then f i else if i = b then g i else 0) =
      f a + g b := by
  classical
  calc
    (∑ i, if i = a then f i else if i = b then g i else 0) =
        ∑ i, ((if i = a then f i else 0) +
          (if i = b then g i else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hia : i = a
      · subst i
        simp [hab]
      · by_cases hib : i = b
        · subst i
          simp [hia]
        · simp [hia, hib]
    _ = f a + g b := by
      rw [Finset.sum_add_distrib]
      simp

/-- Uma coluna de aresta contém exatamente os dois termos de suas
extremidades. -/
theorem graphKernel_pair_columnLoss {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (target prior : ι → ℝ)
    (coefficient x : ℝ) (edge : edges)
    (hloopless : edge.val.1 ≠ edge.val.2) :
    POM.columnLoss (graphKernel edges target coefficient)
        target (fun _ => 1) prior (Sum.inl edge) x =
      prior edge.val.1 * graphEdgeMass target coefficient edge.val *
          |x - target edge.val.1| +
        prior edge.val.2 * graphEdgeMass target coefficient edge.val *
          |x - target edge.val.2| := by
  classical
  unfold POM.columnLoss
  simp only [graphKernel, div_one, mul_ite, ite_mul, mul_zero, zero_mul]
  change
    (∑ i, if i = edge.val.1 then
          prior i * graphEdgeMass target coefficient edge.val *
            |x - target i|
        else if i = edge.val.2 then
          prior i * graphEdgeMass target coefficient edge.val *
            |x - target i|
        else 0) =
      prior edge.val.1 * graphEdgeMass target coefficient edge.val *
          |x - target edge.val.1| +
        prior edge.val.2 * graphEdgeMass target coefficient edge.val *
          |x - target edge.val.2|
  exact sum_two_eq_indicators edge.val.1 edge.val.2
    (fun i => prior i * graphEdgeMass target coefficient edge.val *
      |x - target i|)
    (fun i => prior i * graphEdgeMass target coefficient edge.val *
      |x - target i|) hloopless

/-- Uma coluna privada tem mínimo zero no alvo do próprio vértice. -/
theorem graphKernel_private_columnLoss {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (target prior : ι → ℝ)
    (coefficient x : ℝ) (privateVertex : ι) :
    POM.columnLoss (graphKernel edges target coefficient)
        target (fun _ => 1) prior (Sum.inr privateVertex) x =
      prior privateVertex *
        (1 - graphIncidentMass edges target coefficient privateVertex) *
        |x - target privateVertex| := by
  classical
  unfold POM.columnLoss
  simp [graphKernel, eq_comm]

/-- O mínimo de cada coluna compartilhada é o coeficiente da aresta vezes a
menor massa a priori de suas extremidades. -/
theorem graphKernel_pair_column_lower {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (target prior : ι → ℝ)
    (coefficient x : ℝ) (edge : edges)
    (hprior : ∀ i, 0 ≤ prior i) (hcoefficient : 0 ≤ coefficient)
    (hloopless : edge.val.1 ≠ edge.val.2)
    (htarget : target edge.val.1 ≠ target edge.val.2) :
    coefficient * min (prior edge.val.1) (prior edge.val.2) ≤
      POM.columnLoss (graphKernel edges target coefficient)
        target (fun _ => 1) prior (Sum.inl edge) x := by
  have habs : 0 < |target edge.val.1 - target edge.val.2| := by
    rw [abs_pos]
    exact sub_ne_zero.mpr htarget
  have hbase := twoPointAbsolute_lower
    (prior edge.val.1) (prior edge.val.2)
    (target edge.val.1) (target edge.val.2) x
    (hprior edge.val.1) (hprior edge.val.2)
  have hmass : 0 ≤ graphEdgeMass target coefficient edge.val :=
    graphEdgeMass_nonneg target coefficient edge.val hcoefficient
  have hscaled := mul_le_mul_of_nonneg_left hbase hmass
  rw [graphKernel_pair_columnLoss
    edges target prior coefficient x edge hloopless]
  calc
    coefficient * min (prior edge.val.1) (prior edge.val.2) =
        graphEdgeMass target coefficient edge.val *
          (min (prior edge.val.1) (prior edge.val.2) *
            |target edge.val.1 - target edge.val.2|) := by
          unfold graphEdgeMass
          field_simp [ne_of_gt habs]
          ring
    _ ≤ graphEdgeMass target coefficient edge.val *
          (prior edge.val.1 * |x - target edge.val.1| +
            prior edge.val.2 * |x - target edge.val.2|) := hscaled
    _ = prior edge.val.1 * graphEdgeMass target coefficient edge.val *
          |x - target edge.val.1| +
        prior edge.val.2 * graphEdgeMass target coefficient edge.val *
          |x - target edge.val.2| := by ring

/-- Decodificador de Bayes explícito para o kernel gráfico. -/
noncomputable def graphBayesAction {ι : Type*}
    (edges : Finset (ι × ι)) (target prior : ι → ℝ) :
    GraphOutput edges → ℝ
  | Sum.inl edge =>
      if prior edge.val.1 ≤ prior edge.val.2
      then target edge.val.2 else target edge.val.1
  | Sum.inr privateVertex => target privateVertex

/-- O decodificador explícito atinge o mínimo de cada coluna compartilhada. -/
theorem graphBayesAction_pair_column {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (target prior : ι → ℝ)
    (coefficient : ℝ) (edge : edges)
    (hloopless : edge.val.1 ≠ edge.val.2)
    (htarget : target edge.val.1 ≠ target edge.val.2) :
    POM.columnLoss (graphKernel edges target coefficient)
        target (fun _ => 1) prior (Sum.inl edge)
          (graphBayesAction edges target prior (Sum.inl edge)) =
      coefficient * min (prior edge.val.1) (prior edge.val.2) := by
  rw [graphKernel_pair_columnLoss
    edges target prior coefficient _ edge hloopless]
  simp only [graphBayesAction]
  have habs : |target edge.val.1 - target edge.val.2| ≠ 0 :=
    abs_ne_zero.mpr (sub_ne_zero.mpr htarget)
  by_cases hpriorOrder : prior edge.val.1 ≤ prior edge.val.2
  · rw [if_pos hpriorOrder, min_eq_left hpriorOrder]
    simp only [sub_self, abs_zero, mul_zero, add_zero]
    rw [abs_sub_comm]
    unfold graphEdgeMass
    field_simp [habs]
    ring
  · have hreverse : prior edge.val.2 ≤ prior edge.val.1 :=
      le_of_not_ge hpriorOrder
    rw [if_neg hpriorOrder, min_eq_right hreverse]
    simp only [sub_self, abs_zero, mul_zero, zero_add]
    unfold graphEdgeMass
    field_simp [habs]
    ring

/-- O decodificador explícito anula cada coluna privada. -/
theorem graphBayesAction_private_column {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (target prior : ι → ℝ)
    (coefficient : ℝ) (privateVertex : ι) :
    POM.columnLoss (graphKernel edges target coefficient)
        target (fun _ => 1) prior (Sum.inr privateVertex)
          (graphBayesAction edges target prior (Sum.inr privateVertex)) = 0 := by
  rw [graphKernel_private_columnLoss]
  simp [graphBayesAction]

/-- A soma sobre o subtipo de arestas coincide com o funcional gráfico
armazenado como soma filtrada. -/
theorem graphPairFunctional_eq_edgeSubtype_sum {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (coefficient : ℝ) (prior : ι → ℝ) :
    graphPairFunctional edges (fun _ => coefficient) prior =
      ∑ edge : edges,
        coefficient * min (prior edge.val.1) (prior edge.val.2) := by
  classical
  unfold graphPairFunctional
  simpa only [Finset.attach_eq_univ] using
    (Finset.sum_attach edges
      (fun edge => coefficient * min (prior edge.1) (prior edge.2))).symm

/-- Todo decodificador tem perda Bayes ao menos igual ao funcional pareado. -/
theorem graphKernel_bayes_lower {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (target prior : ι → ℝ)
    (coefficient : ℝ)
    (hprior : ∀ i, 0 ≤ prior i) (hcoefficient : 0 ≤ coefficient)
    (hloopless : ∀ edge ∈ edges, edge.1 ≠ edge.2)
    (htarget : ∀ edge ∈ edges, target edge.1 ≠ target edge.2)
    (hcapacity : ∀ i,
      graphIncidentMass edges target coefficient i ≤ 1)
    (action : GraphOutput edges → ℝ) :
    graphPairFunctional edges (fun _ => coefficient) prior ≤
      POM.bayesLoss (graphKernel edges target coefficient)
        target (fun _ => 1) prior action := by
  rw [POM.bayesLoss_decompose, Fintype.sum_sum_type,
    graphPairFunctional_eq_edgeSubtype_sum]
  have hedge :
      (∑ edge : edges,
          coefficient * min (prior edge.val.1) (prior edge.val.2)) ≤
        ∑ edge : edges,
          POM.columnLoss (graphKernel edges target coefficient)
            target (fun _ => 1) prior (Sum.inl edge)
              (action (Sum.inl edge)) := by
    apply Finset.sum_le_sum
    intro edge hedgeMember
    exact graphKernel_pair_column_lower
      edges target prior coefficient (action (Sum.inl edge)) edge
      hprior hcoefficient
      (hloopless edge.val edge.property) (htarget edge.val edge.property)
  apply hedge.trans
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro privateVertex hprivate
  rw [graphKernel_private_columnLoss]
  exact mul_nonneg
    (mul_nonneg (hprior privateVertex)
      (sub_nonneg.mpr (hcapacity privateVertex)))
    (abs_nonneg _)

/-- O decodificador gráfico explícito atinge exatamente o funcional pareado. -/
theorem graphKernel_bayes_attained {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (target prior : ι → ℝ)
    (coefficient : ℝ)
    (hloopless : ∀ edge ∈ edges, edge.1 ≠ edge.2)
    (htarget : ∀ edge ∈ edges, target edge.1 ≠ target edge.2) :
    POM.bayesLoss (graphKernel edges target coefficient)
        target (fun _ => 1) prior (graphBayesAction edges target prior) =
      graphPairFunctional edges (fun _ => coefficient) prior := by
  rw [POM.bayesLoss_decompose, Fintype.sum_sum_type,
    graphPairFunctional_eq_edgeSubtype_sum]
  have hedge :
      (∑ edge : edges,
          POM.columnLoss (graphKernel edges target coefficient)
            target (fun _ => 1) prior (Sum.inl edge)
              (graphBayesAction edges target prior (Sum.inl edge))) =
        ∑ edge : edges,
          coefficient * min (prior edge.val.1) (prior edge.val.2) := by
    apply Finset.sum_congr rfl
    intro edge hedgeMember
    exact graphBayesAction_pair_column
      edges target prior coefficient edge
      (hloopless edge.val edge.property) (htarget edge.val edge.property)
  rw [hedge]
  have hprivate :
      (∑ privateVertex,
        POM.columnLoss (graphKernel edges target coefficient)
          target (fun _ => 1) prior (Sum.inr privateVertex)
            (graphBayesAction edges target prior (Sum.inr privateVertex))) = 0 := by
    apply Finset.sum_eq_zero
    intro privateVertex hprivateMember
    exact graphBayesAction_private_column
      edges target prior coefficient privateVertex
  rw [hprivate, add_zero]

/-- Identificação exata do mínimo de Bayes do kernel gráfico para cada prior. -/
theorem graphKernel_bayes_minimum {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (target prior : ι → ℝ)
    (coefficient : ℝ)
    (hprior : POM.IsPrior prior) (hcoefficient : 0 ≤ coefficient)
    (hloopless : ∀ edge ∈ edges, edge.1 ≠ edge.2)
    (htarget : ∀ edge ∈ edges, target edge.1 ≠ target edge.2)
    (hcapacity : ∀ i,
      graphIncidentMass edges target coefficient i ≤ 1) :
    POM.IsMinimumValue
      (fun action => POM.bayesLoss
        (graphKernel edges target coefficient)
        target (fun _ => 1) prior action)
      (graphPairFunctional edges (fun _ => coefficient) prior) := by
  constructor
  · intro action
    exact graphKernel_bayes_lower edges target prior coefficient
      hprior.1 hcoefficient hloopless htarget hcapacity action
  · exact ⟨graphBayesAction edges target prior,
      graphKernel_bayes_attained edges target prior coefficient
        hloopless htarget⟩

/-- A densidade máxima do grafo é exatamente o maior mínimo de Bayes dos
priors do kernel construído. -/
theorem graphKernel_dual_density_exact {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (coefficient : ℝ) :
    (∀ prior : ι → ℝ, POM.IsPrior prior →
      graphPairFunctional edges (fun _ => coefficient) prior ≤
        maximumWeightedDensity edges (fun _ => coefficient) (fun _ => 1)) ∧
    ∃ prior : ι → ℝ, POM.IsPrior prior ∧
      graphPairFunctional edges (fun _ => coefficient) prior =
        maximumWeightedDensity edges (fun _ => coefficient) (fun _ => 1) := by
  rcases maximumWeightedDensity_dual_exact
      edges (fun _ => coefficient) (fun _ : ι => 1) (by simp) with
    ⟨hupper, prior, hprior, hpriorOptimal⟩
  have hheight (p : ι → ℝ) : priorHeight (fun _ : ι => 1) p = p := by
    funext i
    simp [priorHeight]
  refine ⟨?_, prior, hprior, ?_⟩
  · intro p hp
    simpa [hheight p] using hupper p hp
  · simpa [hheight prior] using hpriorOptimal

/-- Uma média Bayes sob qualquer prior é limitada pelo pior risco de linha. -/
theorem bayesLoss_le_worst_univ {ι ν : Type*}
    [Fintype ι] [Nonempty ι] [Fintype ν]
    (K : ι → ν → ℝ) (target scale prior : ι → ℝ)
    (hprior : POM.IsPrior prior) (action : ν → ℝ) :
    POM.bayesLoss K target scale prior action ≤
      POM.worstLoss
        (fun candidate i => POM.rowLoss K target scale candidate i)
        Finset.univ (Finset.univ_nonempty) action := by
  classical
  unfold POM.bayesLoss
  calc
    (∑ i, prior i * POM.rowLoss K target scale action i) ≤
        ∑ i, prior i *
          POM.worstLoss
            (fun candidate j => POM.rowLoss K target scale candidate j)
            Finset.univ Finset.univ_nonempty action := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup'
          (fun j => POM.rowLoss K target scale action j)
          (by simp : i ∈ (Finset.univ : Finset ι)))
        (hprior.1 i)
    _ = POM.worstLoss
          (fun candidate i => POM.rowLoss K target scale candidate i)
          Finset.univ Finset.univ_nonempty action := by
      rw [← Finset.sum_mul, hprior.2]
      simp

/-- Teorema completo da ponte grafo--kernel: o valor minimax do kernel
pareado coincide exatamente com a densidade induzida máxima. -/
theorem graphKernel_minimax_eq_density {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (target : ι → ℝ) (coefficient : ℝ)
    (hcoefficient : 0 ≤ coefficient)
    (hloopless : ∀ edge ∈ edges, edge.1 ≠ edge.2)
    (htarget : ∀ edge ∈ edges, target edge.1 ≠ target edge.2)
    (hcapacity : ∀ i,
      graphIncidentMass edges target coefficient i ≤ 1) :
    POM.IsMinimaxValue
      (fun action i => POM.rowLoss
        (graphKernel edges target coefficient)
        target (fun _ => 1) action i)
      Finset.univ Finset.univ_nonempty
      (maximumWeightedDensity edges (fun _ => coefficient) (fun _ => 1)) := by
  classical
  let K := graphKernel edges target coefficient
  let scale : ι → ℝ := fun _ => 1
  have hK : POM.IsKernel K :=
    graphKernel_isKernel edges target coefficient hcoefficient hcapacity
  have hscale : POM.HasPositiveScale scale := by
    intro i
    norm_num [scale]
  rcases POM.kernelFiniteMinimax_exists_certificate
      K target scale hK hscale with
    ⟨value, prior, action, hprior, hlower, hbayesLower,
      hrowUpper, hbayesEq, hcolumns⟩
  rcases graphKernel_dual_density_exact edges coefficient with
    ⟨hdualUpper, maximizingPrior, hmaximizingPrior, hmaximizing⟩
  have hvalueUpper : value ≤
      maximumWeightedDensity edges (fun _ => coefficient) (fun _ => 1) := by
    calc
      value ≤ POM.bayesLoss K target scale prior
          (graphBayesAction edges target prior) :=
        hbayesLower (graphBayesAction edges target prior)
      _ = graphPairFunctional edges (fun _ => coefficient) prior := by
        exact graphKernel_bayes_attained
          edges target prior coefficient hloopless htarget
      _ ≤ maximumWeightedDensity edges
          (fun _ => coefficient) (fun _ => 1) := hdualUpper prior hprior
  have hdensityLower :
      maximumWeightedDensity edges (fun _ => coefficient) (fun _ => 1) ≤
        value := by
    calc
      maximumWeightedDensity edges (fun _ => coefficient) (fun _ => 1) =
          graphPairFunctional edges (fun _ => coefficient)
            maximizingPrior := hmaximizing.symm
      _ ≤ POM.bayesLoss K target scale maximizingPrior action := by
        exact graphKernel_bayes_lower
          edges target maximizingPrior coefficient hmaximizingPrior.1
          hcoefficient hloopless htarget hcapacity action
      _ ≤ POM.worstLoss
          (fun candidate i => POM.rowLoss K target scale candidate i)
          Finset.univ Finset.univ_nonempty action :=
        bayesLoss_le_worst_univ K target scale maximizingPrior
          hmaximizingPrior action
      _ ≤ value := by
        unfold POM.worstLoss
        apply Finset.sup'_le
        intro i hi
        exact hrowUpper i
  have hvalue : value =
      maximumWeightedDensity edges (fun _ => coefficient) (fun _ => 1) :=
    le_antisymm hvalueUpper hdensityLower
  rw [← hvalue]
  constructor
  · intro candidate
    rcases hlower candidate with ⟨i, hi⟩
    exact hi.trans (Finset.le_sup'
      (fun j => POM.rowLoss K target scale candidate j)
      (by simp : i ∈ (Finset.univ : Finset ι)))
  · refine ⟨action, ?_⟩
    apply le_antisymm
    · unfold POM.worstLoss
      apply Finset.sup'_le
      intro i hi
      exact hrowUpper i
    · rcases hlower action with ⟨i, hi⟩
      exact hi.trans (Finset.le_sup'
        (fun j => POM.rowLoss K target scale action j)
        (by simp : i ∈ (Finset.univ : Finset ι)))

/-- Versão localizada do argumento de camadas: basta controlar os conjuntos
contidos em um suporte permitido. -/
theorem graphPairFunctional_le_density_on_support {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (edges : Finset (ι × ι)) (edgeWeight : ι × ι → ℝ)
    (vertexWeight height : ι → ℝ) (density : ℝ)
    (allowed : Finset ι)
    (hheight : ∀ i, 0 ≤ height i)
    (hallowed : positiveSupport height ⊆ allowed)
    (hbound : ∀ vertices : Finset ι, vertices ⊆ allowed →
      inducedEdgeWeight edges edgeWeight vertices ≤
        density * ∑ i ∈ vertices, vertexWeight i) :
    graphPairFunctional edges edgeWeight height ≤
      density * graphVertexFunctional vertexWeight height := by
  classical
  generalize hmeasure : (positiveSupport height).card = measure
  induction measure using Nat.strong_induction_on generalizing height with
  | h measure ih =>
      by_cases hsupport : (positiveSupport height).Nonempty
      · let remainder := peelPositiveLayer height
        have hremainderNonneg : ∀ i, 0 ≤ remainder i :=
          peelPositiveLayer_nonneg height hheight
        have hstrict : positiveSupport remainder ⊂ positiveSupport height :=
          peelPositiveLayer_support_ssubset height hheight hsupport
        have hremainderAllowed : positiveSupport remainder ⊆ allowed :=
          hstrict.subset.trans hallowed
        have hcard : (positiveSupport remainder).card < measure := by
          rw [← hmeasure]
          exact Finset.card_lt_card hstrict
        have hinduction := ih (positiveSupport remainder).card hcard
          remainder hremainderNonneg hremainderAllowed rfl
        have hδ : 0 ≤ (positiveSupport height).inf' hsupport height :=
          (positiveLayer_pos height hsupport).le
        have hlayer := mul_le_mul_of_nonneg_left
          (hbound (positiveSupport height) hallowed) hδ
        rw [graphPairFunctional_peel edges edgeWeight height hheight hsupport,
          graphVertexFunctional_peel vertexWeight height hheight hsupport]
        calc
          (positiveSupport height).inf' hsupport height *
                inducedEdgeWeight edges edgeWeight (positiveSupport height) +
              graphPairFunctional edges edgeWeight remainder ≤
            (positiveSupport height).inf' hsupport height *
                (density * ∑ i ∈ positiveSupport height, vertexWeight i) +
              density * graphVertexFunctional vertexWeight remainder :=
            add_le_add hlayer hinduction
          _ = density *
              ((positiveSupport height).inf' hsupport height *
                  (∑ i ∈ positiveSupport height, vertexWeight i) +
                graphVertexFunctional vertexWeight remainder) := by ring
      · have hzero : ∀ i, height i = 0 := by
          intro i
          have hnot : ¬ 0 < height i := by
            intro hi
            apply hsupport
            exact ⟨i, by simpa [positiveSupport] using hi⟩
          exact le_antisymm (le_of_not_gt hnot) (hheight i)
        simp [graphPairFunctional, graphVertexFunctional, hzero]

end PerfisMinimax
