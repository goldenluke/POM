import Mathlib
import POM.KernelFinito

namespace POM

/-!
Camada analítica elementar para kernels estocásticos finitos.

Este arquivo define a perda por linha, a perda Bayes separável por colunas,
certificados duais por limites inferiores coluna a coluna e conjuntos de
subnível. A dualidade forte continua sendo uma etapa distinta; aqui são
mecanizados a decomposição algébrica, a dualidade fraca certificada, a
convexidade dos subníveis e o passo de Helly que produz subfamílias pequenas.
-/

def IsKernel {ι ν : Type*} [Fintype ν] (K : ι → ν → ℝ) : Prop :=
  (∀ i v, 0 ≤ K i v) ∧ ∀ i, ∑ v, K i v = 1

def HasPositiveScale {ι : Type*} (scale : ι → ℝ) : Prop :=
  ∀ i, 0 < scale i

noncomputable def rowLoss {ι ν : Type*} [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (action : ν → ℝ) (i : ι) : ℝ :=
  ∑ v, (K i v / scale i) * |action v - target i|

noncomputable def bayesLoss {ι ν : Type*} [Fintype ι] [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (prior : ι → ℝ) (action : ν → ℝ) : ℝ :=
  ∑ i, prior i * rowLoss K target scale action i

noncomputable def columnLoss {ι ν : Type*} [Fintype ι]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (prior : ι → ℝ) (v : ν) (x : ℝ) : ℝ :=
  ∑ i, prior i * (K i v / scale i) * |x - target i|

def IsColumnCertificate {ι ν : Type*} [Fintype ι]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (prior : ι → ℝ) (certificate : ν → ℝ) : Prop :=
  ∀ v x, certificate v ≤ columnLoss K target scale prior v x

def feasibleSet {ι ν : Type*} [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (i : ι) (level : ℝ) : Set (ν → ℝ) :=
  {action | rowLoss K target scale action i ≤ level}

noncomputable def weightedAbs {ι : Type*} [Fintype ι]
    (weight target : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i, weight i * |x - target i|

noncomputable def rightBalance {ι : Type*} [Fintype ι]
    (weight target : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i, if x < target i then -weight i else weight i

noncomputable def leftBalance {ι : Type*} [Fintype ι]
    (weight target : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i, if target i < x then -weight i else weight i

/-- Condição de mediana ponderada escrita como não negatividade dos dois
balanços de massa. A massa em `target i = x` conta a favor nos dois lados. -/
def IsWeightedMedian {ι : Type*} [Fintype ι]
    (weight target : ι → ℝ) (x : ℝ) : Prop :=
  0 ≤ rightBalance weight target x ∧ 0 ≤ leftBalance weight target x

noncomputable def clipAction {ν : Type*}
    (lower upper : ℝ) (hlowerUpper : lower ≤ upper)
    (action : ν → ℝ) : ν → ℝ :=
  fun v => Set.projIcc lower upper hlowerUpper (action v)

noncomputable def totalVariation {ν : Type*} [Fintype ν]
    (p q : ν → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ v, |p v - q v|

noncomputable def worstLoss {ι A : Type*}
    (loss : A → ι → ℝ) (indices : Finset ι) (hindices : indices.Nonempty)
    (action : A) : ℝ :=
  indices.sup' hindices (loss action)

def IsMinimaxValue {ι A : Type*}
    (loss : A → ι → ℝ) (indices : Finset ι) (hindices : indices.Nonempty)
    (value : ℝ) : Prop :=
  (∀ action, value ≤ worstLoss loss indices hindices action) ∧
    ∃ action, worstLoss loss indices hindices action = value

def IsMinimumValue {A : Type*} (objective : A → ℝ) (value : ℝ) : Prop :=
  (∀ action, value ≤ objective action) ∧
    ∃ action, objective action = value

theorem rowLoss_nonneg {ι ν : Type*} [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (hK : IsKernel K) (hscale : HasPositiveScale scale)
    (action : ν → ℝ) (i : ι) :
    0 ≤ rowLoss K target scale action i := by
  classical
  unfold rowLoss
  exact Finset.sum_nonneg fun v _ =>
    mul_nonneg (div_nonneg (hK.1 i v) (le_of_lt (hscale i))) (abs_nonneg _)

theorem clipAction_error_le {ι ν : Type*}
    (target : ι → ℝ) (lower upper : ℝ)
    (hlowerUpper : lower ≤ upper) (action : ν → ℝ)
    (i : ι) (v : ν) (htarget : target i ∈ Set.Icc lower upper) :
    |clipAction lower upper hlowerUpper action v - target i| ≤
      |action v - target i| := by
  have hcontract := Set.abs_projIcc_sub_projIcc
    (a := lower) (b := upper) (c := action v) (d := target i) hlowerUpper
  have hfixed : Set.projIcc lower upper hlowerUpper (target i) =
      ⟨target i, htarget⟩ := Set.projIcc_of_mem hlowerUpper htarget
  simpa [clipAction, hfixed] using hcontract

/-- Projetar cada ação no intervalo dos alvos não aumenta a perda de nenhuma
linha cujo alvo pertence ao intervalo. -/
theorem rowLoss_clip_le {ι ν : Type*} [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (hK : IsKernel K) (hscale : HasPositiveScale scale)
    (lower upper : ℝ) (hlowerUpper : lower ≤ upper)
    (action : ν → ℝ) (i : ι)
    (htarget : target i ∈ Set.Icc lower upper) :
    rowLoss K target scale
        (clipAction lower upper hlowerUpper action) i ≤
      rowLoss K target scale action i := by
  classical
  unfold rowLoss
  refine Finset.sum_le_sum fun v _ => ?_
  exact mul_le_mul_of_nonneg_left
    (clipAction_error_le target lower upper hlowerUpper action i v htarget)
    (div_nonneg (hK.1 i v) (le_of_lt (hscale i)))

/-- A perda de cada linha é contínua no vetor finito de ações. -/
theorem rowLoss_continuous {ι ν : Type*} [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ) (i : ι) :
    Continuous (fun action : ν → ℝ =>
      rowLoss K target scale action i) := by
  classical
  unfold rowLoss
  apply continuous_finset_sum
  intro v _
  exact continuous_const.mul
    ((continuous_apply v).sub continuous_const).abs

/-- O máximo sobre uma família finita não vazia de perdas por linha é
contínuo. -/
theorem worstRowLoss_continuous {ι ν : Type*} [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (indices : Finset ι) (hindices : indices.Nonempty) :
    Continuous (fun action : ν → ℝ =>
      worstLoss
        (fun candidate i => rowLoss K target scale candidate i)
        indices hindices action) := by
  unfold worstLoss
  apply Continuous.finset_sup'_apply hindices
  intro i _
  exact rowLoss_continuous K target scale i

/-- Depois do truncamento ao intervalo dos alvos, a continuidade e a
compacidade fornecem uma ação que atinge o valor minimax de qualquer
subfamília finita não vazia. -/
theorem kernelMinimaxValue_exists {ι ν : Type*} [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (hK : IsKernel K) (hscale : HasPositiveScale scale)
    (indices : Finset ι) (hindices : indices.Nonempty) :
    ∃ value, IsMinimaxValue
      (fun action i => rowLoss K target scale action i)
      indices hindices value := by
  classical
  let lower : ℝ := indices.inf' hindices target
  let upper : ℝ := indices.sup' hindices target
  let base : ι := hindices.choose
  have hbase : base ∈ indices := hindices.choose_spec
  have hlowerUpper : lower ≤ upper := by
    exact (Finset.inf'_le target hbase).trans
      (Finset.le_sup' target hbase)
  let box : Set (ν → ℝ) :=
    Set.Icc (fun _ => lower) (fun _ => upper)
  have hboxCompact : IsCompact box := by
    dsimp [box]
    exact isCompact_Icc
  have hboxNonempty : box.Nonempty := by
    refine ⟨(fun _ => lower), ?_⟩
    exact ⟨le_rfl, fun _ => hlowerUpper⟩
  let objective : (ν → ℝ) → ℝ := fun action =>
    worstLoss
      (fun candidate i => rowLoss K target scale candidate i)
      indices hindices action
  have hobjectiveContinuous : Continuous objective := by
    exact worstRowLoss_continuous K target scale indices hindices
  obtain ⟨optimal, hoptimalBox, hoptimal⟩ :=
    hboxCompact.exists_isMinOn hboxNonempty
      hobjectiveContinuous.continuousOn
  let value : ℝ := objective optimal
  refine ⟨value, ?_, optimal, rfl⟩
  intro candidate
  let clipped : ν → ℝ :=
    clipAction lower upper hlowerUpper candidate
  have hclippedBox : clipped ∈ box := by
    change (fun _ => lower) ≤ clipped ∧ clipped ≤ (fun _ => upper)
    constructor
    · intro v
      exact (Set.projIcc lower upper hlowerUpper (candidate v)).property.1
    · intro v
      exact (Set.projIcc lower upper hlowerUpper (candidate v)).property.2
  have hminimum : objective optimal ≤ objective clipped :=
    hoptimal hclippedBox
  have hclip : objective clipped ≤ objective candidate := by
    unfold objective worstLoss
    apply Finset.sup'_le
    intro i hi
    have htarget : target i ∈ Set.Icc lower upper := by
      exact ⟨Finset.inf'_le target hi, Finset.le_sup' target hi⟩
    have hrow :
        rowLoss K target scale clipped i ≤
          rowLoss K target scale candidate i := by
      simpa [clipped] using
        rowLoss_clip_le K target scale hK hscale lower upper
          hlowerUpper candidate i htarget
    exact hrow.trans (Finset.le_sup' (fun j =>
      rowLoss K target scale candidate j) hi)
  exact hminimum.trans hclip

/-- Desigualdade de variação total para uma função com valores em `[0,D]`. -/
theorem expectation_diff_le_totalVariation {ν : Type*} [Fintype ν]
    (p q f : ν → ℝ) (D : ℝ)
    (hp : ∑ v, p v = 1) (hq : ∑ v, q v = 1)
    (hf0 : ∀ v, 0 ≤ f v) (hfD : ∀ v, f v ≤ D) :
    |(∑ v, p v * f v) - ∑ v, q v * f v| ≤
      D * totalVariation p q := by
  classical
  have hzero : ∑ v, (p v - q v) = 0 := by
    rw [Finset.sum_sub_distrib, hp, hq]
    ring
  have hcenter (v : ν) : |f v - D / 2| ≤ D / 2 := by
    rw [abs_le]
    constructor <;> linarith [hf0 v, hfD v]
  have hrecenter :
      (∑ v, p v * f v) - ∑ v, q v * f v =
        ∑ v, (p v - q v) * (f v - D / 2) := by
    calc
      (∑ v, p v * f v) - ∑ v, q v * f v =
          ∑ v, (p v - q v) * f v := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro v _
            ring
      _ = ∑ v, (p v - q v) * (f v - D / 2) := by
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hzero]
            ring
  rw [hrecenter]
  calc
    |∑ v, (p v - q v) * (f v - D / 2)| ≤
        ∑ v, |(p v - q v) * (f v - D / 2)| := by
      simpa using Finset.abs_sum_le_sum_abs
        (fun v => (p v - q v) * (f v - D / 2)) Finset.univ
    _ ≤ ∑ v, |p v - q v| * (D / 2) := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hcenter v) (abs_nonneg _)
    _ = D * totalVariation p q := by
      rw [← Finset.sum_mul]
      simp [totalVariation]
      ring

/-- Perturbar uma linha do kernel altera sua perda, para ações truncadas, no
máximo pela amplitude normalizada vezes a variação total da linha. -/
theorem rowLoss_kernel_diff_le_totalVariation {ι ν : Type*} [Fintype ν]
    (K K' : ι → ν → ℝ) (target scale : ι → ℝ)
    (hK : IsKernel K) (hK' : IsKernel K')
    (hscale : HasPositiveScale scale)
    (action : ν → ℝ) (i : ι) (D : ℝ)
    (hbound : ∀ v, |action v - target i| ≤ D) :
    |rowLoss K target scale action i -
        rowLoss K' target scale action i| ≤
      (D / scale i) * totalVariation (K i) (K' i) := by
  classical
  let deviation : ν → ℝ := fun v => |action v - target i|
  have hexpect := expectation_diff_le_totalVariation
    (K i) (K' i) deviation D (hK.2 i) (hK'.2 i)
    (fun v => abs_nonneg _) (fun v => hbound v)
  have hrow (M : ι → ν → ℝ) :
      rowLoss M target scale action i =
        (1 / scale i) * ∑ v, M i v * deviation v := by
    unfold rowLoss
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    dsimp [deviation]
    ring
  have hinv : 0 ≤ (1 / scale i : ℝ) := by
    exact one_div_nonneg.mpr (le_of_lt (hscale i))
  calc
    |rowLoss K target scale action i - rowLoss K' target scale action i| =
        (1 / scale i) *
          |(∑ v, K i v * deviation v) - ∑ v, K' i v * deviation v| := by
      rw [hrow K, hrow K', ← mul_sub, abs_mul, abs_of_nonneg hinv]
    _ ≤ (1 / scale i) * (D * totalVariation (K i) (K' i)) :=
      mul_le_mul_of_nonneg_left hexpect hinv
    _ = (D / scale i) * totalVariation (K i) (K' i) := by
      ring

/-- Uma cota uniforme linha a linha é preservada pelo máximo finito. -/
theorem worstLoss_stability {ι A : Type*}
    (loss loss' : A → ι → ℝ)
    (indices : Finset ι) (hindices : indices.Nonempty) (r : ℝ)
    (hclose : ∀ action i, i ∈ indices →
      |loss action i - loss' action i| ≤ r) (action : A) :
    |worstLoss loss indices hindices action -
        worstLoss loss' indices hindices action| ≤ r := by
  have hforward : worstLoss loss indices hindices action ≤
      worstLoss loss' indices hindices action + r := by
    unfold worstLoss
    apply Finset.sup'_le
    intro i hi
    have hpoint := (abs_le.mp (hclose action i hi)).2
    have hmax := Finset.le_sup' (loss' action) hi
    linarith
  have hbackward : worstLoss loss' indices hindices action ≤
      worstLoss loss indices hindices action + r := by
    unfold worstLoss
    apply Finset.sup'_le
    intro i hi
    have hpoint := (abs_le.mp (hclose action i hi)).1
    have hmax := Finset.le_sup' (loss action) hi
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Se dois problemas minimax atingidos têm perdas uniformemente próximas,
seus valores ótimos estão à mesma distância uniforme. -/
theorem minimaxValue_stability {ι A : Type*}
    (loss loss' : A → ι → ℝ)
    (indices : Finset ι) (hindices : indices.Nonempty)
    (value value' r : ℝ)
    (hvalue : IsMinimaxValue loss indices hindices value)
    (hvalue' : IsMinimaxValue loss' indices hindices value')
    (hclose : ∀ action i, i ∈ indices →
      |loss action i - loss' action i| ≤ r) :
    |value - value'| ≤ r := by
  rcases hvalue.2 with ⟨action, haction⟩
  rcases hvalue'.2 with ⟨action', haction'⟩
  have hforAction := worstLoss_stability
    loss loss' indices hindices r hclose action
  have hforAction' := worstLoss_stability
    loss loss' indices hindices r hclose action'
  have hupper : value - value' ≤ r := by
    have hmin := hvalue.1 action'
    have hdist := (abs_le.mp hforAction').2
    linarith
  have hlower : -r ≤ value - value' := by
    have hmin := hvalue'.1 action
    have hdist := (abs_le.mp hforAction).1
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Especialização da estabilidade minimax a dois kernels finitos numa classe
de ações cuja amplitude de erro é uniformemente limitada. -/
theorem kernelMinimaxValue_stability {ι ν A : Type*} [Fintype ν]
    (K K' : ι → ν → ℝ) (target scale : ι → ℝ)
    (decode : A → ν → ℝ)
    (indices : Finset ι) (hindices : indices.Nonempty)
    (D r value value' : ℝ)
    (hK : IsKernel K) (hK' : IsKernel K')
    (hscale : HasPositiveScale scale)
    (hbounded : ∀ action i, i ∈ indices → ∀ v,
      |decode action v - target i| ≤ D)
    (hradius : ∀ i, i ∈ indices →
      (D / scale i) * totalVariation (K i) (K' i) ≤ r)
    (hvalue : IsMinimaxValue
      (fun action i => rowLoss K target scale (decode action) i)
      indices hindices value)
    (hvalue' : IsMinimaxValue
      (fun action i => rowLoss K' target scale (decode action) i)
      indices hindices value') :
    |value - value'| ≤ r := by
  apply minimaxValue_stability
    (fun action i => rowLoss K target scale (decode action) i)
    (fun action i => rowLoss K' target scale (decode action) i)
    indices hindices value value' r hvalue hvalue'
  intro action i hi
  exact (rowLoss_kernel_diff_le_totalVariation
    K K' target scale hK hK' hscale (decode action) i D
    (hbounded action i hi)).trans (hradius i hi)

/-- Uma cota uniforme linha a linha controla a perda de Bayes de um prior
fixado. -/
theorem bayesLoss_kernel_diff_le_uniform {ι ν : Type*}
    [Fintype ι] [Fintype ν]
    (K K' : ι → ν → ℝ) (target scale prior : ι → ℝ)
    (action : ν → ℝ) (radius : ℝ)
    (hprior : IsPrior prior)
    (hclose : ∀ i,
      |rowLoss K target scale action i -
        rowLoss K' target scale action i| ≤ radius) :
    |bayesLoss K target scale prior action -
        bayesLoss K' target scale prior action| ≤ radius := by
  classical
  have hrewrite :
      bayesLoss K target scale prior action -
          bayesLoss K' target scale prior action =
        ∑ i, prior i *
          (rowLoss K target scale action i -
            rowLoss K' target scale action i) := by
    unfold bayesLoss
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hrewrite]
  calc
    |∑ i, prior i *
        (rowLoss K target scale action i -
          rowLoss K' target scale action i)| ≤
        ∑ i, |prior i *
          (rowLoss K target scale action i -
            rowLoss K' target scale action i)| := by
      simpa using Finset.abs_sum_le_sum_abs
        (fun i => prior i *
          (rowLoss K target scale action i -
            rowLoss K' target scale action i)) Finset.univ
    _ ≤ ∑ i, prior i * radius := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hprior.1 i)]
      exact mul_le_mul_of_nonneg_left (hclose i) (hprior.1 i)
    _ = radius := by rw [← Finset.sum_mul, hprior.2, one_mul]

/-- Mínimos atingidos de duas funções uniformemente próximas diferem no
máximo pelo mesmo raio. -/
theorem minimumValue_stability {A : Type*}
    (objective objective' : A → ℝ) (value value' radius : ℝ)
    (hvalue : IsMinimumValue objective value)
    (hvalue' : IsMinimumValue objective' value')
    (hclose : ∀ action, |objective action - objective' action| ≤ radius) :
    |value - value'| ≤ radius := by
  rcases hvalue.2 with ⟨action, haction⟩
  rcases hvalue'.2 with ⟨action', haction'⟩
  have hupper : value - value' ≤ radius := by
    have hmin := hvalue.1 action'
    have hdist := (abs_le.mp (hclose action')).2
    linarith
  have hlower : -radius ≤ value - value' := by
    have hmin := hvalue'.1 action
    have hdist := (abs_le.mp (hclose action)).1
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Estabilidade, sob variação total, do valor de Bayes de um prior fixado
quando os dois mínimos são atingidos na mesma classe de decodificadores. -/
theorem kernelBayesValue_stability {ι ν A : Type*}
    [Fintype ι] [Fintype ν]
    (K K' : ι → ν → ℝ) (target scale prior : ι → ℝ)
    (decode : A → ν → ℝ) (D radius value value' : ℝ)
    (hK : IsKernel K) (hK' : IsKernel K')
    (hscale : HasPositiveScale scale)
    (hprior : IsPrior prior)
    (hbounded : ∀ action i v,
      |decode action v - target i| ≤ D)
    (hradius : ∀ i,
      (D / scale i) * totalVariation (K i) (K' i) ≤ radius)
    (hvalue : IsMinimumValue
      (fun action => bayesLoss K target scale prior (decode action)) value)
    (hvalue' : IsMinimumValue
      (fun action => bayesLoss K' target scale prior (decode action)) value') :
    |value - value'| ≤ radius := by
  apply minimumValue_stability
    (fun action => bayesLoss K target scale prior (decode action))
    (fun action => bayesLoss K' target scale prior (decode action))
    value value' radius hvalue hvalue'
  intro action
  apply bayesLoss_kernel_diff_le_uniform
    K K' target scale prior (decode action) radius hprior
  intro i
  exact (rowLoss_kernel_diff_le_totalVariation
    K K' target scale hK hK' hscale (decode action) i D
    (hbounded action i)).trans (hradius i)

theorem bayesLoss_decompose {ι ν : Type*} [Fintype ι] [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (prior : ι → ℝ) (action : ν → ℝ) :
    bayesLoss K target scale prior action =
      ∑ v, columnLoss K target scale prior v (action v) := by
  classical
  calc
    bayesLoss K target scale prior action =
        ∑ i, ∑ v, prior i * ((K i v / scale i) * |action v - target i|) := by
          simp [bayesLoss, rowLoss, Finset.mul_sum]
    _ = ∑ v, ∑ i, prior i * ((K i v / scale i) * |action v - target i|) := by
          rw [Finset.sum_comm]
    _ = ∑ v, columnLoss K target scale prior v (action v) := by
          simp [columnLoss, mul_assoc]

/-- Um minimizador global da perda Bayes separável minimiza cada coluna
individualmente. -/
theorem bayesMinimizer_columnMinimizer {ι ν : Type*}
    [Fintype ι] [Fintype ν] [DecidableEq ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (prior : ι → ℝ) (minimizer : ν → ℝ)
    (hminimizer : ∀ action,
      bayesLoss K target scale prior minimizer ≤
        bayesLoss K target scale prior action) :
    ∀ v x,
      columnLoss K target scale prior v (minimizer v) ≤
        columnLoss K target scale prior v x := by
  intro v x
  let changed := Function.update minimizer v x
  have htotal := hminimizer changed
  rw [bayesLoss_decompose, bayesLoss_decompose] at htotal
  let originalTerm : ν → ℝ := fun j =>
    columnLoss K target scale prior j (minimizer j)
  let changedTerm : ν → ℝ := fun j =>
    columnLoss K target scale prior j (changed j)
  have hrest :
      ∑ j ∈ Finset.univ.erase v, changedTerm j =
        ∑ j ∈ Finset.univ.erase v, originalTerm j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
    simp [changedTerm, originalTerm, changed, Function.update_of_ne hjv]
  have hsplit :
      originalTerm v + ∑ j ∈ Finset.univ.erase v, originalTerm j ≤
        changedTerm v + ∑ j ∈ Finset.univ.erase v, changedTerm j := by
    calc
      originalTerm v + ∑ j ∈ Finset.univ.erase v, originalTerm j =
          ∑ j, originalTerm j :=
        Finset.add_sum_erase Finset.univ originalTerm (Finset.mem_univ v)
      _ ≤ ∑ j, changedTerm j := by
        simpa [originalTerm, changedTerm] using htotal
      _ = changedTerm v + ∑ j ∈ Finset.univ.erase v, changedTerm j :=
        (Finset.add_sum_erase Finset.univ changedTerm (Finset.mem_univ v)).symm
  rw [hrest] at hsplit
  have hatV : changed v = x := by simp [changed]
  dsimp [originalTerm, changedTerm] at hsplit
  rw [hatV] at hsplit
  linarith

theorem weightedAbs_mono_right {ι : Type*} [Fintype ι]
    (weight target : ι → ℝ) (m z : ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hmz : m ≤ z)
    (hbalance : 0 ≤ rightBalance weight target m) :
    weightedAbs weight target m ≤ weightedAbs weight target z := by
  classical
  let d := z - m
  have hd : 0 ≤ d := sub_nonneg.mpr hmz
  have hpoint : ∀ i : ι,
      d * (if m < target i then -weight i else weight i) ≤
        weight i * |z - target i| - weight i * |m - target i| := by
    intro i
    by_cases hi : m < target i
    · have htriangle : |m - target i| ≤ |m - z| + |z - target i| := by
        calc
          |m - target i| = |(m - z) + (z - target i)| := by
            congr 1
            ring
          _ ≤ |m - z| + |z - target i| := abs_add_le _ _
      have hdist : |m - z| = d := by
        rw [abs_of_nonpos (sub_nonpos.mpr hmz)]
        simp [d]
      have hlower : -d ≤ |z - target i| - |m - target i| := by
        rw [hdist] at htriangle
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlower (hweight i)
      simp only [hi, if_true]
      dsimp [d]
      convert hmul using 1 <;> ring
    · have htm : target i ≤ m := le_of_not_gt hi
      have htz : target i ≤ z := htm.trans hmz
      simp only [hi, if_false, abs_of_nonneg (sub_nonneg.mpr htz),
        abs_of_nonneg (sub_nonneg.mpr htm)]
      dsimp [d]
      ring_nf
      exact le_rfl
  have hsum :
      ∑ i, d * (if m < target i then -weight i else weight i) ≤
        ∑ i, (weight i * |z - target i| - weight i * |m - target i|) :=
    Finset.sum_le_sum fun i _ => hpoint i
  have hmain : d * rightBalance weight target m ≤
      weightedAbs weight target z - weightedAbs weight target m := by
    simpa [rightBalance, weightedAbs, Finset.mul_sum, Finset.sum_sub_distrib] using hsum
  have hnonneg : 0 ≤ d * rightBalance weight target m :=
    mul_nonneg hd hbalance
  linarith

theorem weightedAbs_mono_left {ι : Type*} [Fintype ι]
    (weight target : ι → ℝ) (z m : ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hzm : z ≤ m)
    (hbalance : 0 ≤ leftBalance weight target m) :
    weightedAbs weight target m ≤ weightedAbs weight target z := by
  classical
  let d := m - z
  have hd : 0 ≤ d := sub_nonneg.mpr hzm
  have hpoint : ∀ i : ι,
      d * (if target i < m then -weight i else weight i) ≤
        weight i * |z - target i| - weight i * |m - target i| := by
    intro i
    by_cases hi : target i < m
    · have htriangle : |m - target i| ≤ |m - z| + |z - target i| := by
        calc
          |m - target i| = |(m - z) + (z - target i)| := by
            congr 1
            ring
          _ ≤ |m - z| + |z - target i| := abs_add_le _ _
      have hdist : |m - z| = d := by
        rw [abs_of_nonneg (sub_nonneg.mpr hzm)]
      have hlower : -d ≤ |z - target i| - |m - target i| := by
        rw [hdist] at htriangle
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlower (hweight i)
      simp only [hi, if_true]
      dsimp [d]
      convert hmul using 1 <;> ring
    · have hmt : m ≤ target i := le_of_not_gt hi
      have hzt : z ≤ target i := hzm.trans hmt
      simp only [hi, if_false, abs_of_nonpos (sub_nonpos.mpr hzt),
        abs_of_nonpos (sub_nonpos.mpr hmt)]
      dsimp [d]
      ring_nf
      exact le_rfl
  have hsum :
      ∑ i, d * (if target i < m then -weight i else weight i) ≤
        ∑ i, (weight i * |z - target i| - weight i * |m - target i|) :=
    Finset.sum_le_sum fun i _ => hpoint i
  have hmain : d * leftBalance weight target m ≤
      weightedAbs weight target z - weightedAbs weight target m := by
    simpa [leftBalance, weightedAbs, Finset.mul_sum, Finset.sum_sub_distrib] using hsum
  have hnonneg : 0 ≤ d * leftBalance weight target m :=
    mul_nonneg hd hbalance
  linarith

/-- A condição de balanço caracteriza um minimizador da soma finita de
desvios absolutos ponderados. -/
theorem weightedMedian_minimizes {ι : Type*} [Fintype ι]
    (weight target : ι → ℝ) (m : ℝ)
    (hweight : ∀ i, 0 ≤ weight i)
    (hmedian : IsWeightedMedian weight target m) :
    ∀ z, weightedAbs weight target m ≤ weightedAbs weight target z := by
  intro z
  rcases le_total m z with hmz | hzm
  · exact weightedAbs_mono_right weight target m z hweight hmz hmedian.1
  · exact weightedAbs_mono_left weight target z m hweight hzm hmedian.2

theorem weightedAbs_shift_right {ι : Type*} [Fintype ι]
    (weight target : ι → ℝ) (m epsilon : ℝ)
    (hepsilon : 0 ≤ epsilon)
    (hgap : ∀ i, m < target i → epsilon ≤ target i - m) :
    weightedAbs weight target (m + epsilon) -
        weightedAbs weight target m =
      epsilon * rightBalance weight target m := by
  classical
  rw [weightedAbs, weightedAbs, rightBalance,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : m < target i
  · have hz : m + epsilon ≤ target i := by
      linarith [hgap i hi]
    rw [if_pos hi, abs_of_nonpos (sub_nonpos.mpr hz),
      abs_of_nonpos (sub_nonpos.mpr hi.le)]
    ring
  · have htm : target i ≤ m := le_of_not_gt hi
    have htz : target i ≤ m + epsilon := by linarith
    rw [if_neg hi, abs_of_nonneg (sub_nonneg.mpr htz),
      abs_of_nonneg (sub_nonneg.mpr htm)]
    ring

theorem weightedAbs_shift_left {ι : Type*} [Fintype ι]
    (weight target : ι → ℝ) (m epsilon : ℝ)
    (hepsilon : 0 ≤ epsilon)
    (hgap : ∀ i, target i < m → epsilon ≤ m - target i) :
    weightedAbs weight target (m - epsilon) -
        weightedAbs weight target m =
      epsilon * leftBalance weight target m := by
  classical
  rw [weightedAbs, weightedAbs, leftBalance,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : target i < m
  · have hz : target i ≤ m - epsilon := by
      linarith [hgap i hi]
    rw [if_pos hi, abs_of_nonneg (sub_nonneg.mpr hz),
      abs_of_nonneg (sub_nonneg.mpr hi.le)]
    ring
  · have hmt : m ≤ target i := le_of_not_gt hi
    have hzt : m - epsilon ≤ target i := by linarith
    rw [if_neg hi, abs_of_nonpos (sub_nonpos.mpr hzt),
      abs_of_nonpos (sub_nonpos.mpr hmt)]
    ring

theorem weightedMedian_of_minimizes {ι : Type*} [Fintype ι]
    (weight target : ι → ℝ) (m : ℝ)
    (hweight : ∀ i, 0 ≤ weight i)
    (hminimizer : ∀ z,
      weightedAbs weight target m ≤ weightedAbs weight target z) :
    IsWeightedMedian weight target m := by
  classical
  constructor
  · by_contra hright
    have hrightNeg : rightBalance weight target m < 0 := lt_of_not_ge hright
    let indices : Finset ι := Finset.univ.filter fun i => m < target i
    have hindices : indices.Nonempty := by
      by_contra hempty
      have hall : ∀ i, ¬m < target i := by
        intro i hi
        have : i ∈ indices := by simp [indices, hi]
        exact hempty ⟨i, this⟩
      have hbalance : rightBalance weight target m = ∑ i, weight i := by
        unfold rightBalance
        apply Finset.sum_congr rfl
        intro i _
        simp [hall i]
      have hsum : 0 ≤ ∑ i, weight i :=
        Finset.sum_nonneg fun i _ => hweight i
      rw [hbalance] at hrightNeg
      linarith
    let gap : ι → ℝ := fun i => target i - m
    let minimumGap : ℝ := indices.inf' hindices gap
    obtain ⟨j, hj, hminimum⟩ :=
      Finset.exists_mem_eq_inf' hindices gap
    have hminimumPositive : 0 < minimumGap := by
      dsimp [minimumGap]
      rw [hminimum]
      exact sub_pos.mpr (Finset.mem_filter.mp hj).2
    let epsilon : ℝ := minimumGap / 2
    have hepsilon : 0 < epsilon := by
      dsimp [epsilon]
      linarith
    have hgap : ∀ i, m < target i → epsilon ≤ target i - m := by
      intro i hi
      have hiIndices : i ∈ indices := by simp [indices, hi]
      have hminimumLe : minimumGap ≤ gap i :=
        Finset.inf'_le gap hiIndices
      dsimp [epsilon, gap] at *
      linarith
    have hshift := weightedAbs_shift_right
      weight target m epsilon hepsilon.le hgap
    have hoptimal := hminimizer (m + epsilon)
    have hnonneg : 0 ≤
        weightedAbs weight target (m + epsilon) -
          weightedAbs weight target m := sub_nonneg.mpr hoptimal
    rw [hshift] at hnonneg
    have hproduct : epsilon * rightBalance weight target m < 0 :=
      mul_neg_of_pos_of_neg hepsilon hrightNeg
    linarith
  · by_contra hleft
    have hleftNeg : leftBalance weight target m < 0 := lt_of_not_ge hleft
    let indices : Finset ι := Finset.univ.filter fun i => target i < m
    have hindices : indices.Nonempty := by
      by_contra hempty
      have hall : ∀ i, ¬target i < m := by
        intro i hi
        have : i ∈ indices := by simp [indices, hi]
        exact hempty ⟨i, this⟩
      have hbalance : leftBalance weight target m = ∑ i, weight i := by
        unfold leftBalance
        apply Finset.sum_congr rfl
        intro i _
        simp [hall i]
      have hsum : 0 ≤ ∑ i, weight i :=
        Finset.sum_nonneg fun i _ => hweight i
      rw [hbalance] at hleftNeg
      linarith
    let gap : ι → ℝ := fun i => m - target i
    let minimumGap : ℝ := indices.inf' hindices gap
    obtain ⟨j, hj, hminimum⟩ :=
      Finset.exists_mem_eq_inf' hindices gap
    have hminimumPositive : 0 < minimumGap := by
      dsimp [minimumGap]
      rw [hminimum]
      exact sub_pos.mpr (Finset.mem_filter.mp hj).2
    let epsilon : ℝ := minimumGap / 2
    have hepsilon : 0 < epsilon := by
      dsimp [epsilon]
      linarith
    have hgap : ∀ i, target i < m → epsilon ≤ m - target i := by
      intro i hi
      have hiIndices : i ∈ indices := by simp [indices, hi]
      have hminimumLe : minimumGap ≤ gap i :=
        Finset.inf'_le gap hiIndices
      dsimp [epsilon, gap] at *
      linarith
    have hshift := weightedAbs_shift_left
      weight target m epsilon hepsilon.le hgap
    have hoptimal := hminimizer (m - epsilon)
    have hnonneg : 0 ≤
        weightedAbs weight target (m - epsilon) -
          weightedAbs weight target m := sub_nonneg.mpr hoptimal
    rw [hshift] at hnonneg
    have hproduct : epsilon * leftBalance weight target m < 0 :=
      mul_neg_of_pos_of_neg hepsilon hleftNeg
    linarith

theorem weightedMedian_iff_minimizes {ι : Type*} [Fintype ι]
    (weight target : ι → ℝ) (m : ℝ)
    (hweight : ∀ i, 0 ≤ weight i) :
    IsWeightedMedian weight target m ↔
      ∀ z, weightedAbs weight target m ≤ weightedAbs weight target z := by
  constructor
  · exact weightedMedian_minimizes weight target m hweight
  · exact weightedMedian_of_minimizes weight target m hweight

/-- Medianas ponderadas por coluna produzem diretamente um certificado dual
válido para a perda Bayes separável. -/
theorem weightedMedians_formColumnCertificate {ι ν : Type*}
    [Fintype ι] [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (prior : ι → ℝ) (median : ν → ℝ)
    (hK : IsKernel K) (hscale : HasPositiveScale scale)
    (hprior : IsPrior prior)
    (hmedian : ∀ v, IsWeightedMedian
      (fun i => prior i * (K i v / scale i)) target (median v)) :
    IsColumnCertificate K target scale prior
      (fun v => columnLoss K target scale prior v (median v)) := by
  intro v x
  have hweight : ∀ i, 0 ≤ prior i * (K i v / scale i) := by
    intro i
    exact mul_nonneg (hprior.1 i)
      (div_nonneg (hK.1 i v) (le_of_lt (hscale i)))
  have hmin := weightedMedian_minimizes
    (fun i => prior i * (K i v / scale i)) target (median v)
    hweight (hmedian v) x
  simpa [weightedAbs, columnLoss, mul_assoc] using hmin

/-- Um certificado inferior por coluna fornece dualidade fraca contra qualquer
ação factível no nível declarado. -/
theorem certifiedDual_le_feasible {ι ν : Type*}
    [Fintype ι] [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (prior : ι → ℝ) (certificate : ν → ℝ)
    (J : Finset ι) (action : ν → ℝ) (level : ℝ)
    (hprior : IsPrior prior)
    (hsupport : SupportedOn prior J)
    (hcertificate : IsColumnCertificate K target scale prior certificate)
    (hfeasible : ∀ i ∈ J, rowLoss K target scale action i ≤ level) :
    ∑ v, certificate v ≤ level := by
  classical
  calc
    ∑ v, certificate v ≤
        ∑ v, columnLoss K target scale prior v (action v) :=
      Finset.sum_le_sum fun v _ => hcertificate v (action v)
    _ = bayesLoss K target scale prior action :=
      (bayesLoss_decompose K target scale prior action).symm
    _ ≤ ∑ i, prior i * level := by
      unfold bayesLoss
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : prior i = 0
      · simp [hi]
      · exact mul_le_mul_of_nonneg_left
          (hfeasible i (hsupport i hi)) (hprior.1 i)
    _ = level := by
      rw [← Finset.sum_mul, hprior.2]
      simp

theorem rowLoss_convex {ι ν : Type*} [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (hK : IsKernel K) (hscale : HasPositiveScale scale) (i : ι) :
    ConvexOn ℝ Set.univ (fun action : ν → ℝ =>
      rowLoss K target scale action i) := by
  classical
  have hterm : ∀ v : ν, ConvexOn ℝ Set.univ (fun action : ν → ℝ =>
      (K i v / scale i) * |action v - target i|) := by
    intro v
    let evaluation : (ν → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun action => action v
        map_add' := by intro x y; rfl
        map_smul' := by intro c x; rfl }
    have hdist : ConvexOn ℝ Set.univ (fun x : ℝ => dist x (target i)) :=
      convexOn_univ_dist (target i)
    have heval : ConvexOn ℝ Set.univ (fun action : ν → ℝ =>
        |action v - target i|) := by
      simpa [evaluation, Real.dist_eq] using hdist.comp_linearMap evaluation
    have hweight : 0 ≤ K i v / scale i :=
      div_nonneg (hK.1 i v) (le_of_lt (hscale i))
    simpa [smul_eq_mul] using heval.smul hweight
  have hsum : ∀ t : Finset ν,
      ConvexOn ℝ Set.univ (fun action : ν → ℝ =>
        ∑ v ∈ t, (K i v / scale i) * |action v - target i|) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        simpa using (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set (ν → ℝ))))
    | @insert v t hv ih =>
        simpa [Finset.sum_insert, hv] using (hterm v).add ih
  simpa [rowLoss] using hsum Finset.univ

theorem feasibleSet_convex {ι ν : Type*} [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (hK : IsKernel K) (hscale : HasPositiveScale scale)
    (i : ι) (level : ℝ) :
    Convex ℝ (feasibleSet K target scale i level) := by
  simpa [feasibleSet] using
    (rowLoss_convex K target scale hK hscale i).convex_le level

/-- Forma contrapositiva finita de Helly: se a interseção total é vazia,
alguma subfamília de tamanho no máximo dimensão mais um já é vazia. -/
theorem exists_small_empty_subfamily {ι E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (family : ι → Set E) (indices : Finset ι)
    (hconvex : ∀ i ∈ indices, Convex ℝ (family i))
    (hempty : (⋂ i ∈ indices, family i) = ∅) :
    ∃ J : Finset ι, J ⊆ indices ∧
      J.card ≤ Module.finrank ℝ E + 1 ∧
      (⋂ i ∈ J, family i) = ∅ := by
  classical
  by_contra hsmall
  have hinter : ∀ J ⊆ indices,
      J.card ≤ Module.finrank ℝ E + 1 →
      (⋂ i ∈ J, family i).Nonempty := by
    intro J hJ hcard
    apply Set.nonempty_iff_ne_empty.mpr
    intro hJempty
    exact hsmall ⟨J, hJ, hcard, hJempty⟩
  have hall := Convex.helly_theorem' hconvex hinter
  rw [hempty] at hall
  exact Set.not_nonempty_empty hall

/-- Aplicação de Helly aos conjuntos de factibilidade de um kernel finito. -/
theorem exists_small_infeasible_family {ι ν : Type*}
    [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (hK : IsKernel K) (hscale : HasPositiveScale scale)
    (indices : Finset ι) (level : ℝ)
    (hempty : (⋂ i ∈ indices, feasibleSet K target scale i level) = ∅) :
    ∃ J : Finset ι, J ⊆ indices ∧
      J.card ≤ Fintype.card ν + 1 ∧
      (⋂ i ∈ J, feasibleSet K target scale i level) = ∅ := by
  classical
  simpa [Module.finrank_pi] using
    (exists_small_empty_subfamily
      (family := fun i => feasibleSet K target scale i level)
      (indices := indices)
      (fun i hi => feasibleSet_convex K target scale hK hscale i level)
      hempty)

end POM
