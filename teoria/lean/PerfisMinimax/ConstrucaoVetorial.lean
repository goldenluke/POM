import PerfisMinimax.InterpolacaoVetorial
import PerfisMinimax.CoeficientesLagrange

namespace PerfisMinimax

open Polynomial

/-!
Problema local completo da construção vetorial: os resíduos de polinômios de
grau menor que `r` formam a restrição afim certificada pelos pesos nodais, e
um interpolante em todos os nós salvo um atinge o menor peso.
-/

/-- Resíduo do polinômio de decisão em um nó da construção. -/
def lagrangeResidual {ι : Type*} (r : ℕ) (node : ι → ℝ)
    (polynomial : ℝ[X]) (i : ι) : ℝ :=
  polynomial.eval (node i) - node i ^ r

/-- Objetivo local ponderado associado a uma hiperaresta de `r + 1` nós. -/
noncomputable def lagrangeLocalObjective {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (r : ℕ) (node weight : ι → ℝ)
    (polynomial : ℝ[X]) : ℝ :=
  ∑ i ∈ indices, weight i *
    |Lagrange.nodalWeight indices node i *
      lagrangeResidual r node polynomial i|

/-- Todo polinômio admissível paga pelo menos o menor peso local. -/
theorem lagrangeLocalObjective_lower {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (r : ℕ) (node weight : ι → ℝ)
    (hcard : indices.card = r + 1)
    (hinjective : Set.InjOn node indices)
    (hweight : ∀ i ∈ indices, 0 ≤ weight i)
    (polynomial : ℝ[X])
    (hdegree : polynomial.degree < (r : WithBot ℕ)) :
    indices.inf' (by
      apply Finset.card_pos.mp
      omega) weight ≤
      lagrangeLocalObjective indices r node weight polynomial := by
  let hindices : indices.Nonempty := by
    apply Finset.card_pos.mp
    omega
  apply weightedL1_affine_lower indices hindices weight
    (fun i => Lagrange.nodalWeight indices node i *
      lagrangeResidual r node polynomial i) hweight
  exact lagrangePolynomial_residual_relation
    indices r node hcard hinjective polynomial hdegree

/-- Interpolar `t^r` em todos os nós salvo um produz um polinômio admissível
cujos resíduos escalados se concentram no nó omitido. -/
theorem lagrangeOmitOne_scaledResidual {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (r : ℕ) (node : ι → ℝ)
    (hcard : indices.card = r + 1)
    (hinjective : Set.InjOn node indices)
    (omitted : ι) (homitted : omitted ∈ indices) :
    let polynomial := Lagrange.interpolate (indices.erase omitted) node
      (fun i => node i ^ r)
    polynomial.degree < (r : WithBot ℕ) ∧
      Lagrange.nodalWeight indices node omitted *
        lagrangeResidual r node polynomial omitted = -1 ∧
      ∀ i ∈ indices, i ≠ omitted →
        lagrangeResidual r node polynomial i = 0 := by
  let polynomial := Lagrange.interpolate (indices.erase omitted) node
    (fun i => node i ^ r)
  have hinjectiveErase : Set.InjOn node (indices.erase omitted) :=
    hinjective.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
  have hcardErase : (indices.erase omitted).card = r := by
    rw [Finset.card_erase_of_mem homitted, hcard]
    omega
  have hdegree : polynomial.degree < (r : WithBot ℕ) := by
    have hinterpolateDegree := Lagrange.degree_interpolate_lt
      (r := fun i => node i ^ r) hinjectiveErase
    simpa [polynomial, hcardErase] using hinterpolateDegree
  have hzero : ∀ i ∈ indices, i ≠ omitted →
      lagrangeResidual r node polynomial i = 0 := by
    intro i hi hne
    have hierase : i ∈ indices.erase omitted :=
      Finset.mem_erase.mpr ⟨hne, hi⟩
    have heval := Lagrange.eval_interpolate_at_node
      (r := fun j => node j ^ r) hinjectiveErase hierase
    change polynomial.eval (node i) = node i ^ r at heval
    unfold lagrangeResidual
    rw [heval]
    ring
  have hrelation := lagrangePolynomial_residual_relation
    indices r node hcard hinjective polynomial hdegree
  have hsingle :
      (∑ i ∈ indices, Lagrange.nodalWeight indices node i *
        lagrangeResidual r node polynomial i) =
      Lagrange.nodalWeight indices node omitted *
        lagrangeResidual r node polynomial omitted := by
    rw [Finset.sum_eq_single omitted]
    · intro i hi hne
      rw [hzero i hi hne]
      ring
    · exact fun hnot => (hnot homitted).elim
  refine ⟨hdegree, ?_, hzero⟩
  rw [← hsingle]
  exact hrelation

/-- O menor peso local é atingido por um interpolante que omite um índice de
peso mínimo. -/
theorem lagrangeLocalObjective_attained {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (r : ℕ) (node weight : ι → ℝ)
    (hcard : indices.card = r + 1)
    (hinjective : Set.InjOn node indices) :
    let hindices : indices.Nonempty := by
      apply Finset.card_pos.mp
      omega
    ∃ polynomial : ℝ[X],
      polynomial.degree < (r : WithBot ℕ) ∧
      lagrangeLocalObjective indices r node weight polynomial =
        indices.inf' hindices weight := by
  let hindices : indices.Nonempty := by
    apply Finset.card_pos.mp
    omega
  obtain ⟨minimumIndex, hminimumIndex, hminimum⟩ :=
    Finset.exists_mem_eq_inf' hindices weight
  let polynomial := Lagrange.interpolate (indices.erase minimumIndex) node
    (fun i => node i ^ r)
  obtain ⟨hdegree, hminimumResidual, hotherResidual⟩ :=
    lagrangeOmitOne_scaledResidual indices r node hcard hinjective
      minimumIndex hminimumIndex
  refine ⟨polynomial, hdegree, ?_⟩
  rw [hminimum]
  unfold lagrangeLocalObjective
  rw [Finset.sum_eq_single minimumIndex]
  · rw [hminimumResidual]
    simp
  · intro i hi hne
    rw [hotherResidual i hi hne]
    simp
  · exact fun hnot => (hnot hminimumIndex).elim

/-- Valor exato do problema local polinomial: mínimo e construção ótima. -/
theorem lagrangeLocalObjective_minimum_exact {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (r : ℕ) (node weight : ι → ℝ)
    (hcard : indices.card = r + 1)
    (hinjective : Set.InjOn node indices)
    (hweight : ∀ i ∈ indices, 0 ≤ weight i) :
    let hindices : indices.Nonempty := by
      apply Finset.card_pos.mp
      omega
    (∀ polynomial : ℝ[X], polynomial.degree < (r : WithBot ℕ) →
      indices.inf' hindices weight ≤
        lagrangeLocalObjective indices r node weight polynomial) ∧
    ∃ polynomial : ℝ[X],
      polynomial.degree < (r : WithBot ℕ) ∧
      lagrangeLocalObjective indices r node weight polynomial =
        indices.inf' hindices weight := by
  dsimp only
  constructor
  · intro polynomial hdegree
    exact lagrangeLocalObjective_lower
      indices r node weight hcard hinjective hweight polynomial hdegree
  · exact lagrangeLocalObjective_attained
      indices r node weight hcard hinjective

/-- Interpolante associado a uma distribuição unitária de resíduos escalados
sobre `r + 1` nós. -/
noncomputable def lagrangeAllocationPolynomial {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (r : ℕ) (node allocation : ι → ℝ) : ℝ[X] :=
  Lagrange.interpolate indices node (fun i =>
    node i ^ r - allocation i / Lagrange.nodalWeight indices node i)

/-- Toda alocação de soma um no hiperplano residual é realizada por um
polinômio de grau estritamente menor que `r`. -/
theorem lagrangeAllocationPolynomial_spec {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (r : ℕ) (node allocation : ι → ℝ)
    (hcard : indices.card = r + 1)
    (hinjective : Set.InjOn node indices)
    (hsum : ∑ i ∈ indices, allocation i = 1) :
    (lagrangeAllocationPolynomial indices r node allocation).degree <
        (r : WithBot ℕ) ∧
      ∀ i ∈ indices,
        Lagrange.nodalWeight indices node i *
          lagrangeResidual r node
            (lagrangeAllocationPolynomial indices r node allocation) i =
          -allocation i := by
  classical
  let polynomial := lagrangeAllocationPolynomial indices r node allocation
  have hdegreeCard : polynomial.degree < (indices.card : WithBot ℕ) := by
    simpa [polynomial, lagrangeAllocationPolynomial] using
      (Lagrange.degree_interpolate_lt
        (r := fun i => node i ^ r -
          allocation i / Lagrange.nodalWeight indices node i)
        hinjective)
  have hcoefficient : polynomial.coeff r = 0 := by
    unfold polynomial lagrangeAllocationPolynomial
    rw [lagrangeInterpolate_coeff_top indices r node
      (fun i => node i ^ r -
        allocation i / Lagrange.nodalWeight indices node i)
      hcard hinjective]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    have hmoment :
        (∑ i ∈ indices,
          node i ^ r * Lagrange.nodalWeight indices node i) = 1 := by
      simpa [mul_comm] using
        lagrangeNodalWeight_moment_top indices r node hcard hinjective
    have hcancel :
        (∑ i ∈ indices,
          allocation i / Lagrange.nodalWeight indices node i *
            Lagrange.nodalWeight indices node i) =
          ∑ i ∈ indices, allocation i := by
      apply Finset.sum_congr rfl
      intro i hi
      field_simp [Lagrange.nodalWeight_ne_zero hinjective hi]
    rw [hmoment, hcancel, hsum]
    ring
  have hdegree : polynomial.degree < (r : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    by_cases hmr : m = r
    · subst m
      exact hcoefficient
    · have hrm : r < m := lt_of_le_of_ne hm (Ne.symm hmr)
      apply Polynomial.coeff_eq_zero_of_degree_lt
      calc
        polynomial.degree < (indices.card : WithBot ℕ) := hdegreeCard
        _ = ((r + 1 : ℕ) : WithBot ℕ) := by rw [hcard]
        _ ≤ (m : WithBot ℕ) := by
          exact WithBot.coe_le_coe.mpr hrm
  refine ⟨hdegree, ?_⟩
  intro i hi
  have heval := Lagrange.eval_interpolate_at_node
    (r := fun j => node j ^ r -
      allocation j / Lagrange.nodalWeight indices node j)
    hinjective hi
  change polynomial.eval (node i) =
    node i ^ r - allocation i /
      Lagrange.nodalWeight indices node i at heval
  unfold lagrangeResidual
  rw [heval]
  field_simp [Lagrange.nodalWeight_ne_zero hinjective hi]
  ring

end PerfisMinimax
