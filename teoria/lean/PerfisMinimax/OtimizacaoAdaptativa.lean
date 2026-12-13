import POM.KernelAnalitico

namespace PerfisMinimax

/-!
Núcleo formal das garantias de otimização minimax adaptativa. As declarações
usam as mesmas quantidades dos enunciados matemáticos: custos heterogêneos,
margens de transferência, limites bilaterais e certificados combinados.
-/

/-- No modelo de custos heterogêneos, a triagem é estritamente mais barata
exatamente quando o custo global evitado supera banco e avaliações. -/
theorem heterogeneous_screening_cost_iff {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (bank : ℝ) (global screening : ι → ℝ) (eliminated : Finset ι) :
    bank + (∑ i, screening i) +
          (∑ i ∈ Finset.univ \ eliminated, global i) <
        ∑ i, global i ↔
      bank + (∑ i, screening i) < ∑ i ∈ eliminated, global i := by
  classical
  have hsubset : eliminated ⊆ (Finset.univ : Finset ι) :=
    fun _ _ => Finset.mem_univ _
  have hsplit :
      (∑ i, global i) =
        (∑ i ∈ eliminated, global i) +
          ∑ i ∈ Finset.univ \ eliminated, global i := by
    rw [← Finset.sum_sdiff hsubset]
    ring
  rw [hsplit]
  constructor <;> intro h <;> linarith

/-- Estabilidade simultânea do valor de Bayes reutilizado e do risco minimax
fornece uma aproximação inferior com erro `2 * distance`. -/
theorem transferred_prior_near_optimal
    (transferredBayes referenceRisk candidateRisk distance : ℝ)
    (hbayes : |transferredBayes - referenceRisk| ≤ distance)
    (hrisk : |candidateRisk - referenceRisk| ≤ distance) :
    candidateRisk - 2 * distance ≤ transferredBayes := by
  have hb := (abs_le.mp hbayes).1
  have hr := (abs_le.mp hrisk).2
  linarith

/-- Especialização ponta a ponta da transferência: a estabilidade do valor
de Bayes do prior ótimo e a estabilidade minimax são derivadas das duas
matrizes de kernel por variação total. -/
theorem kernel_transferred_prior_near_optimal
    {ι ν A : Type*} [Fintype ι] [Fintype ν]
    (K K' : ι → ν → ℝ) (target scale prior : ι → ℝ)
    (decode : A → ν → ℝ)
    (indices : Finset ι) (hindices : indices.Nonempty)
    (D radius referenceBayes transferredBayes referenceRisk candidateRisk : ℝ)
    (hK : POM.IsKernel K) (hK' : POM.IsKernel K')
    (hscale : POM.HasPositiveScale scale)
    (hprior : POM.IsPrior prior)
    (hbounded : ∀ action i v, |decode action v - target i| ≤ D)
    (hradius : ∀ i,
      (D / scale i) * POM.totalVariation (K i) (K' i) ≤ radius)
    (hbayes : POM.IsMinimumValue
      (fun action => POM.bayesLoss K target scale prior (decode action))
      referenceBayes)
    (hbayes' : POM.IsMinimumValue
      (fun action => POM.bayesLoss K' target scale prior (decode action))
      transferredBayes)
    (hrisk : POM.IsMinimaxValue
      (fun action i => POM.rowLoss K target scale (decode action) i)
      indices hindices referenceRisk)
    (hrisk' : POM.IsMinimaxValue
      (fun action i => POM.rowLoss K' target scale (decode action) i)
      indices hindices candidateRisk)
    (hoptimal : referenceBayes = referenceRisk) :
    candidateRisk - 2 * radius ≤ transferredBayes := by
  have hBayesStable := POM.kernelBayesValue_stability
    K K' target scale prior decode D radius referenceBayes transferredBayes
    hK hK' hscale hprior hbounded hradius hbayes hbayes'
  have hRiskStable := POM.kernelMinimaxValue_stability
    K K' target scale decode indices hindices D radius
    referenceRisk candidateRisk hK hK' hscale
    (by intro action i hi v; exact hbounded action i v)
    (by intro i hi; exact hradius i) hrisk hrisk'
  apply transferred_prior_near_optimal
    transferredBayes referenceRisk candidateRisk radius
  · rw [← hoptimal, abs_sub_comm]
    exact hBayesStable
  · rw [abs_sub_comm]
    exact hRiskStable

/-- A forma por margem elimina com segurança uma candidata cujo risco excede
a incumbente por mais que duas vezes a distância de transferência. -/
theorem transfer_margin_elimination
    (transferredBayes referenceRisk candidateRisk distance incumbent margin : ℝ)
    (hbayes : |transferredBayes - referenceRisk| ≤ distance)
    (hrisk : |candidateRisk - referenceRisk| ≤ distance)
    (hcandidate : incumbent + margin ≤ candidateRisk)
    (hmargin : 2 * distance ≤ margin) :
    incumbent ≤ transferredBayes := by
  have hnear := transferred_prior_near_optimal
    transferredBayes referenceRisk candidateRisk distance hbayes hrisk
  linarith

/-- Condição diretamente verificável usando apenas o risco certificado da
representação de referência. -/
theorem reference_margin_elimination
    (transferredBayes referenceRisk distance incumbent : ℝ)
    (hbayes : |transferredBayes - referenceRisk| ≤ distance)
    (hreference : incumbent ≤ referenceRisk - distance) :
    incumbent ≤ transferredBayes := by
  have hb := (abs_le.mp hbayes).1
  linarith

/-- Se o trabalho adicional consome no máximo uma fração `epsilon` do
trabalho retomável do solver, o sobrecusto total é limitado por
`1 + epsilon` em relação à busca exaustiva. -/
theorem adaptive_overhead_bound
    (solver screening exhaustive epsilon : ℝ)
    (hsolver : solver ≤ exhaustive)
    (hepsilon : 0 ≤ epsilon)
    (hbudget : screening ≤ epsilon * solver) :
    solver + screening ≤ (1 + epsilon) * exhaustive := by
  have hfactor : 0 ≤ 1 + epsilon := by linarith
  calc
    solver + screening ≤ solver + epsilon * solver := by linarith
    _ = (1 + epsilon) * solver := by ring
    _ ≤ (1 + epsilon) * exhaustive :=
      mul_le_mul_of_nonneg_left hsolver hfactor

/-- Desigualdade elementar que converte uma variável de intervenção
fracionária em uma penalidade positiva. -/
theorem fractional_intervention_penalty
    (selector aggregate cost : ℝ)
    (hselector0 : 0 ≤ selector) (hselector1 : selector ≤ 1) :
    selector * aggregate ≤
      cost * selector + max 0 (aggregate - cost) := by
  by_cases h : 0 ≤ aggregate - cost
  · rw [max_eq_right h]
    nlinarith
  · have hneg : aggregate - cost ≤ 0 := le_of_not_ge h
    rw [max_eq_left hneg]
    nlinarith

/-- Certificado lagrangiano combinado para o custo mínimo de intervenção.
Nenhuma hipótese de integralidade é necessária para a cota. -/
theorem combined_budget_certificate {J V : Type*}
    [Fintype J] [Fintype V]
    (coefficient : J → V → ℝ) (required multiplier : J → ℝ)
    (cost selector : V → ℝ)
    (hmultiplier : ∀ j, 0 ≤ multiplier j)
    (hselector0 : ∀ v, 0 ≤ selector v)
    (hselector1 : ∀ v, selector v ≤ 1)
    (hconstraint : ∀ j, required j ≤
      ∑ v, coefficient j v * selector v) :
    (∑ j, multiplier j * required j) -
        (∑ v, max 0 ((∑ j, multiplier j * coefficient j v) - cost v))
      ≤ ∑ v, cost v * selector v := by
  classical
  have hweighted :
      (∑ j, multiplier j * required j) ≤
        ∑ j, multiplier j * (∑ v, coefficient j v * selector v) := by
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hconstraint j) (hmultiplier j)
  have hrearrange :
      (∑ j, multiplier j * (∑ v, coefficient j v * selector v)) =
        ∑ v, selector v * (∑ j, multiplier j * coefficient j v) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hpenalty :
      (∑ v, selector v * (∑ j, multiplier j * coefficient j v)) ≤
        ∑ v, (cost v * selector v +
          max 0 ((∑ j, multiplier j * coefficient j v) - cost v)) := by
    apply Finset.sum_le_sum
    intro v hv
    exact fractional_intervention_penalty
      (selector v) (∑ j, multiplier j * coefficient j v) (cost v)
      (hselector0 v) (hselector1 v)
  rw [hrearrange] at hweighted
  have htotal := hweighted.trans hpenalty
  simp_rw [Finset.sum_add_distrib] at htotal
  linarith

/-- Uma aresta está coberta quando pelo menos um de seus extremos foi
selecionado para intervenção. -/
def EdgeCovered {V : Type*} [DecidableEq V]
    (selected : Finset V) (edge : V × V) : Prop :=
  edge.1 ∈ selected ∨ edge.2 ∈ selected

/-- Na construção da redução de cobertura de vértices, cada extremo não
privatizado conserva exatamente `1/4` de risco. -/
noncomputable def vertexCoverEdgeResidual {V : Type*} [DecidableEq V]
    (selected : Finset V) (edge : V × V) : ℝ :=
  (if edge.1 ∈ selected then 0 else 1 / 4) +
    (if edge.2 ∈ selected then 0 else 1 / 4)

/-- A meta residual `1/4` é satisfeita para uma aresta exatamente quando a
intervenção cobre essa aresta. -/
theorem vertexCover_edge_residual_iff {V : Type*} [DecidableEq V]
    (selected : Finset V) (edge : V × V) :
    vertexCoverEdgeResidual selected edge ≤ (1 : ℝ) / 4 ↔
      EdgeCovered selected edge := by
  simp only [vertexCoverEdgeResidual, EdgeCovered]
  by_cases hleft : edge.1 ∈ selected <;>
    by_cases hright : edge.2 ∈ selected <;>
      simp [hleft, hright]

/-- Forma familiar da equivalência da redução: todas as restrições
residuais valem se, e somente se, o conjunto selecionado cobre todas as
arestas da instância. -/
theorem vertexCover_residual_family_iff {V : Type*} [DecidableEq V]
    (edges : Finset (V × V)) (selected : Finset V) :
    (∀ edge ∈ edges,
      vertexCoverEdgeResidual selected edge ≤ (1 : ℝ) / 4) ↔
      ∀ edge ∈ edges, EdgeCovered selected edge := by
  constructor <;> intro h edge hedge
  · exact (vertexCover_edge_residual_iff selected edge).mp (h edge hedge)
  · exact (vertexCover_edge_residual_iff selected edge).mpr (h edge hedge)

def IsVertexCoverOf {V : Type*} [DecidableEq V]
    (edges : Finset (V × V)) (selected : Finset V) : Prop :=
  ∀ edge ∈ edges, EdgeCovered selected edge

def IsResidualFeasible {V : Type*} [DecidableEq V]
    (edges : Finset (V × V)) (selected : Finset V) : Prop :=
  ∀ edge ∈ edges,
    vertexCoverEdgeResidual selected edge ≤ (1 : ℝ) / 4

theorem residualFeasible_iff_vertexCover {V : Type*} [DecidableEq V]
    (edges : Finset (V × V)) (selected : Finset V) :
    IsResidualFeasible edges selected ↔ IsVertexCoverOf edges selected :=
  vertexCover_residual_family_iff edges selected

noncomputable def vertexCoverCardinalities {V : Type*}
    [Fintype V] [DecidableEq V] (edges : Finset (V × V)) : Finset ℕ := by
  classical
  exact (Finset.univ.filter (IsVertexCoverOf edges)).image Finset.card

noncomputable def residualInterventionCardinalities {V : Type*}
    [Fintype V] [DecidableEq V] (edges : Finset (V × V)) : Finset ℕ := by
  classical
  exact (Finset.univ.filter (IsResidualFeasible edges)).image Finset.card

theorem vertexCoverCardinalities_nonempty {V : Type*}
    [Fintype V] [DecidableEq V] (edges : Finset (V × V)) :
    (vertexCoverCardinalities edges).Nonempty := by
  classical
  refine ⟨(Finset.univ : Finset V).card, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨Finset.univ, ?_, rfl⟩
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_univ _
  · intro edge hedge
    exact Or.inl (Finset.mem_univ edge.1)

theorem residualInterventionCardinalities_eq_vertexCoverCardinalities
    {V : Type*} [Fintype V] [DecidableEq V]
    (edges : Finset (V × V)) :
    residualInterventionCardinalities edges =
      vertexCoverCardinalities edges := by
  classical
  unfold residualInterventionCardinalities vertexCoverCardinalities
  have hfilter :
      (Finset.univ.filter (IsResidualFeasible edges) : Finset (Finset V)) =
        Finset.univ.filter (IsVertexCoverOf edges) := by
    ext selected
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact residualFeasible_iff_vertexCover edges selected
  rw [hfilter]

theorem residualInterventionCardinalities_nonempty {V : Type*}
    [Fintype V] [DecidableEq V] (edges : Finset (V × V)) :
    (residualInterventionCardinalities edges).Nonempty := by
  classical
  rw [residualInterventionCardinalities_eq_vertexCoverCardinalities edges]
  exact vertexCoverCardinalities_nonempty edges

noncomputable def vertexCoverNumber {V : Type*}
    [Fintype V] [DecidableEq V] (edges : Finset (V × V)) : ℕ :=
  (vertexCoverCardinalities edges).min'
    (vertexCoverCardinalities_nonempty edges)

noncomputable def minimumResidualIntervention {V : Type*}
    [Fintype V] [DecidableEq V] (edges : Finset (V × V)) : ℕ :=
  (residualInterventionCardinalities edges).min'
    (residualInterventionCardinalities_nonempty edges)

/-- Na família binária da redução, o custo cardinal mínimo de atingir
risco residual `1/4` coincide exatamente com o número de cobertura de
vértices. -/
theorem minimumResidualIntervention_eq_vertexCoverNumber {V : Type*}
    [Fintype V] [DecidableEq V] (edges : Finset (V × V)) :
    minimumResidualIntervention edges = vertexCoverNumber edges := by
  classical
  have heq :=
    residualInterventionCardinalities_eq_vertexCoverCardinalities edges
  unfold minimumResidualIntervention vertexCoverNumber
  simp only [heq]

/-- Problema decisório de cobertura de vértices com orçamento cardinal. -/
def HasVertexCoverAtMost {V : Type*} [DecidableEq V]
    (edges : Finset (V × V)) (budget : ℕ) : Prop :=
  ∃ selected : Finset V,
    selected.card ≤ budget ∧ IsVertexCoverOf edges selected

/-- Problema decisório de intervenção residual com o mesmo orçamento. -/
def HasResidualInterventionAtMost {V : Type*} [DecidableEq V]
    (edges : Finset (V × V)) (budget : ℕ) : Prop :=
  ∃ selected : Finset V,
    selected.card ≤ budget ∧ IsResidualFeasible edges selected

/-- Redução semântica completa e preservadora do parâmetro: a instância
residual usa o mesmo conjunto de saídas, o mesmo orçamento e as mesmas
soluções factíveis da cobertura de vértices. -/
theorem residualInterventionDecision_iff_vertexCoverDecision
    {V : Type*} [DecidableEq V]
    (edges : Finset (V × V)) (budget : ℕ) :
    HasResidualInterventionAtMost edges budget ↔
      HasVertexCoverAtMost edges budget := by
  constructor
  · rintro ⟨selected, hbudget, hresidual⟩
    exact ⟨selected, hbudget,
      (residualFeasible_iff_vertexCover edges selected).1 hresidual⟩
  · rintro ⟨selected, hbudget, hcover⟩
    exact ⟨selected, hbudget,
      (residualFeasible_iff_vertexCover edges selected).2 hcover⟩

/-- A transformação decisória preserva literalmente o orçamento. -/
def residualReductionBudget (budget : ℕ) : ℕ := budget

theorem residualReductionBudget_eq (budget : ℕ) :
    residualReductionBudget budget = budget := rfl

noncomputable def twoHistoryRisk (p q : ℚ) : ℚ := p * q / (p + q)

noncomputable def twoHistoryBayes (prior p q : ℚ) : ℚ :=
  min (prior * p) ((1 - prior) * q)

/-- Contraexemplo exato à ordenação exclusiva pelo limite dual
reutilizado. -/
theorem dual_only_ordering_counterexample :
    twoHistoryBayes (1 / 6) (1 / 3) 1 <
        twoHistoryBayes (1 / 6) 1 (1 / 8) ∧
      twoHistoryRisk 1 (1 / 8) < twoHistoryRisk 1 (1 / 5) ∧
      twoHistoryRisk 1 (1 / 5) < twoHistoryRisk (1 / 3) 1 := by
  norm_num [twoHistoryBayes, twoHistoryRisk, min_def]

/-- A seleção pela menor cota superior é `epsilon`-aproximadamente ótima
quando todos os intervalos bilaterais têm largura no máximo `epsilon`. -/
theorem bilateral_search_approximation {R : Type*}
    (risk lower upper : R → ℝ) (chosen : R) (epsilon : ℝ)
    (hlower : ∀ r, lower r ≤ risk r)
    (hupper : ∀ r, risk r ≤ upper r)
    (hgap : ∀ r, upper r - lower r ≤ epsilon)
    (hchosen : ∀ r, upper chosen ≤ upper r) :
    ∀ r, risk chosen ≤ risk r + epsilon := by
  intro r
  calc
    risk chosen ≤ upper chosen := hupper chosen
    _ ≤ upper r := hchosen r
    _ ≤ lower r + epsilon := by linarith [hgap r]
    _ ≤ risk r + epsilon := by linarith [hlower r]

/-- Certificado bilateral no modelo de kernels. Uma soma de certificados
colunares fornece a cota dual inferior; qualquer decodificador com perdas
linha a linha limitadas fornece a cota primal superior. -/
theorem kernel_bilateral_certificate {ι ν : Type*}
    [Fintype ι] [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (indices : Finset ι) (hindices : indices.Nonempty)
    (prior : ι → ℝ) (certificate : ν → ℝ)
    (candidate : ν → ℝ) (value upper : ℝ)
    (hprior : POM.IsPrior prior)
    (hsupport : POM.SupportedOn prior indices)
    (hcertificate : POM.IsColumnCertificate
      K target scale prior certificate)
    (hvalue : POM.IsMinimaxValue
      (fun action i => POM.rowLoss K target scale action i)
      indices hindices value)
    (hcandidate : ∀ i ∈ indices,
      POM.rowLoss K target scale candidate i ≤ upper) :
    (∑ v, certificate v) ≤ value ∧ value ≤ upper := by
  constructor
  · rcases hvalue.2 with ⟨optimal, hoptimal⟩
    apply POM.certifiedDual_le_feasible
      K target scale prior certificate indices optimal value
      hprior hsupport hcertificate
    intro i hi
    have hrow : POM.rowLoss K target scale optimal i ≤
        POM.worstLoss
          (fun action j => POM.rowLoss K target scale action j)
          indices hindices optimal :=
      Finset.le_sup'
        (fun j => POM.rowLoss K target scale optimal j) hi
    rw [hoptimal] at hrow
    exact hrow
  · calc
      value ≤ POM.worstLoss
          (fun action i => POM.rowLoss K target scale action i)
          indices hindices candidate := hvalue.1 candidate
      _ ≤ upper := by
        unfold POM.worstLoss
        apply Finset.sup'_le
        intro i hi
        exact hcandidate i hi

/-- Se o gap do certificado bilateral concreto é no máximo `epsilon`,
ambas as distâncias entre o valor minimax e seus limites são no máximo
`epsilon`. -/
theorem kernel_bilateral_gap_approximation {ι ν : Type*}
    [Fintype ι] [Fintype ν]
    (K : ι → ν → ℝ) (target scale : ι → ℝ)
    (indices : Finset ι) (hindices : indices.Nonempty)
    (prior : ι → ℝ) (certificate : ν → ℝ)
    (candidate : ν → ℝ) (value upper epsilon : ℝ)
    (hprior : POM.IsPrior prior)
    (hsupport : POM.SupportedOn prior indices)
    (hcertificate : POM.IsColumnCertificate
      K target scale prior certificate)
    (hvalue : POM.IsMinimaxValue
      (fun action i => POM.rowLoss K target scale action i)
      indices hindices value)
    (hcandidate : ∀ i ∈ indices,
      POM.rowLoss K target scale candidate i ≤ upper)
    (hgap : upper - (∑ v, certificate v) ≤ epsilon) :
    value - (∑ v, certificate v) ≤ epsilon ∧
      upper - value ≤ epsilon := by
  have hbounds := kernel_bilateral_certificate
    K target scale indices hindices prior certificate candidate value upper
    hprior hsupport hcertificate hvalue hcandidate
  constructor <;> linarith

/-- Um certificado bilateral com limites coincidentes reconhece o risco
exato sem uma nova otimização. -/
theorem bilateral_exact_of_zero_gap
    (lower risk upper : ℝ)
    (hlower : lower ≤ risk) (hupper : risk ≤ upper)
    (hgap : lower = upper) :
    risk = lower := by
  linarith

/-- Limite dual acima da incumbente certifica descarte seguro. -/
theorem bilateral_safe_discard
    (lower risk incumbent : ℝ)
    (hlower : lower ≤ risk) (hdiscard : incumbent ≤ lower) :
    incumbent ≤ risk := hdiscard.trans hlower

/-- Limite primal estritamente abaixo da incumbente certifica melhoria. -/
theorem bilateral_safe_accept
    (risk upper incumbent : ℝ)
    (hupper : risk ≤ upper) (haccept : upper < incumbent) :
    risk < incumbent := hupper.trans_lt haccept

/-- Um par primal--dual transferido por kernels a distância `eta` possui gap
bilateral no máximo `2 * eta`. -/
theorem proximity_bilateral_gap
    (lower upper reference eta : ℝ)
    (hlower : reference - eta ≤ lower)
    (hupper : upper ≤ reference + eta) :
    upper - lower ≤ 2 * eta := by
  linarith

/-- Corolário de aproximação por proximidade entre kernels. -/
theorem proximity_search_approximation {R : Type*}
    (risk lower upper : R → ℝ) (chosen : R) (eta : ℝ)
    (hlower : ∀ r, lower r ≤ risk r)
    (hupper : ∀ r, risk r ≤ upper r)
    (hgap : ∀ r, upper r - lower r ≤ 2 * eta)
    (hchosen : ∀ r, upper chosen ≤ upper r) :
    ∀ r, risk chosen ≤ risk r + 2 * eta :=
  bilateral_search_approximation risk lower upper chosen (2 * eta)
    hlower hupper hgap hchosen

end PerfisMinimax
