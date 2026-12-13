import Mathlib

namespace PerfisMinimax

open Polynomial

/-!
Coeficientes de Lagrange usados na construção vetorial: identificação do
coeficiente líder das bases e identidades exatas de momentos.
-/

/-- O coeficiente líder de uma base de Lagrange é o peso nodal correspondente. -/
theorem lagrangeBasis_leadingCoeff {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (node : ι → ℝ) (i : ι) :
    (Lagrange.basis indices node i).leadingCoeff =
      Lagrange.nodalWeight indices node i := by
  rw [Lagrange.basis, Polynomial.leadingCoeff_prod, Lagrange.nodalWeight]
  apply Finset.prod_congr rfl
  intro j hj
  simp [Lagrange.basisDivisor]

/-- Na posição de grau máximo, o coeficiente da base é o peso nodal. -/
theorem lagrangeBasis_coeff_top {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (node : ι → ℝ) (i : ι)
    (hinjective : Set.InjOn node indices) (hi : i ∈ indices) :
    (Lagrange.basis indices node i).coeff (indices.card - 1) =
      Lagrange.nodalWeight indices node i := by
  rw [← Lagrange.natDegree_basis hinjective hi,
    Polynomial.coeff_natDegree, lagrangeBasis_leadingCoeff]

/-- O coeficiente de grau `r` do interpolante é o momento dos valores contra
os pesos nodais quando há exatamente `r + 1` nós. -/
theorem lagrangeInterpolate_coeff_top {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (r : ℕ) (node value : ι → ℝ)
    (hcard : indices.card = r + 1)
    (hinjective : Set.InjOn node indices) :
    (Lagrange.interpolate indices node value).coeff r =
      ∑ i ∈ indices, value i * Lagrange.nodalWeight indices node i := by
  have htop : indices.card - 1 = r := by omega
  rw [Lagrange.interpolate_apply, Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.coeff_C_mul, ← htop,
    lagrangeBasis_coeff_top indices node i hinjective hi]

/-- Fórmula unificada dos momentos dos pesos nodais em `r + 1` nós. -/
theorem lagrangeNodalWeight_moment {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (r q : ℕ) (node : ι → ℝ)
    (hcard : indices.card = r + 1)
    (hinjective : Set.InjOn node indices) (hq : q ≤ r) :
    (∑ i ∈ indices, Lagrange.nodalWeight indices node i * node i ^ q) =
      if r = q then 1 else 0 := by
  have hdegree : ((Polynomial.X : ℝ[X]) ^ q).degree < indices.card := by
    rw [Polynomial.degree_X_pow, hcard, Nat.cast_withBot]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq)
  have hinterpolate :
      (Polynomial.X : ℝ[X]) ^ q =
        Lagrange.interpolate indices node (fun i => node i ^ q) := by
    simpa using Lagrange.eq_interpolate
      (s := indices) (v := node) hinjective hdegree
  have htop : indices.card - 1 = r := by omega
  have hcoefficient :
      (Lagrange.interpolate indices node (fun i => node i ^ q)).coeff r =
        ∑ i ∈ indices, node i ^ q *
          Lagrange.nodalWeight indices node i := by
    rw [Lagrange.interpolate_apply, Polynomial.finset_sum_coeff]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Polynomial.coeff_C_mul, ← htop,
      lagrangeBasis_coeff_top indices node i hinjective hi]
  have := congrArg (fun polynomial : ℝ[X] => polynomial.coeff r) hinterpolate
  change ((Polynomial.X : ℝ[X]) ^ q).coeff r =
    (Lagrange.interpolate indices node (fun i => node i ^ q)).coeff r at this
  rw [hcoefficient] at this
  simpa [Polynomial.coeff_X_pow, mul_comm] using this.symm

/-- Todos os momentos de grau estritamente menor que `r` se anulam. -/
theorem lagrangeNodalWeight_moment_zero {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (r : ℕ) (node : ι → ℝ)
    (hcard : indices.card = r + 1)
    (hinjective : Set.InjOn node indices) (q : Fin r) :
    (∑ i ∈ indices,
      Lagrange.nodalWeight indices node i * node i ^ q.val) = 0 := by
  rw [lagrangeNodalWeight_moment indices r q.val node hcard hinjective q.isLt.le,
    if_neg (Nat.ne_of_gt q.isLt)]

/-- O momento de grau `r` dos pesos nodais é igual a um. -/
theorem lagrangeNodalWeight_moment_top {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (r : ℕ) (node : ι → ℝ)
    (hcard : indices.card = r + 1)
    (hinjective : Set.InjOn node indices) :
    (∑ i ∈ indices,
      Lagrange.nodalWeight indices node i * node i ^ r) = 1 := by
  simpa using lagrangeNodalWeight_moment
    indices r r node hcard hinjective le_rfl

/-- Todo polinômio de grau estritamente menor que `r` tem momento nodal
nulo em uma família de `r + 1` nós distintos. -/
theorem lagrangePolynomial_moment_zero {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (r : ℕ) (node : ι → ℝ)
    (hcard : indices.card = r + 1)
    (hinjective : Set.InjOn node indices) (polynomial : ℝ[X])
    (hdegree : polynomial.degree < (r : WithBot ℕ)) :
    (∑ i ∈ indices, Lagrange.nodalWeight indices node i *
      polynomial.eval (node i)) = 0 := by
  have hdegreeCard : polynomial.degree < (indices.card : WithBot ℕ) := by
    calc
      polynomial.degree < (r : WithBot ℕ) := hdegree
      _ < (indices.card : WithBot ℕ) := by
        rw [hcard, Nat.cast_withBot]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self r)
  have hinterpolate := Lagrange.eq_interpolate
    (s := indices) (v := node) hinjective hdegreeCard
  have hcoefficient := congrArg
    (fun candidate : ℝ[X] => candidate.coeff r) hinterpolate
  change polynomial.coeff r =
    (Lagrange.interpolate indices node
      (fun i => polynomial.eval (node i))).coeff r at hcoefficient
  rw [lagrangeInterpolate_coeff_top
    indices r node (fun i => polynomial.eval (node i))
    hcard hinjective] at hcoefficient
  have hzero : polynomial.coeff r = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt hdegree
  rw [hzero] at hcoefficient
  simpa [mul_comm] using hcoefficient.symm

/-- Para qualquer polinômio admissível, os resíduos escalados pelos pesos
nodais satisfazem exatamente a restrição afim `-1`. -/
theorem lagrangePolynomial_residual_relation {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (r : ℕ) (node : ι → ℝ)
    (hcard : indices.card = r + 1)
    (hinjective : Set.InjOn node indices) (polynomial : ℝ[X])
    (hdegree : polynomial.degree < (r : WithBot ℕ)) :
    (∑ i ∈ indices, Lagrange.nodalWeight indices node i *
      (polynomial.eval (node i) - node i ^ r)) = -1 := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,
    lagrangePolynomial_moment_zero indices r node hcard hinjective
      polynomial hdegree,
    lagrangeNodalWeight_moment_top indices r node hcard hinjective]
  ring

/-- Os pesos nodais fornecem explicitamente todos os coeficientes requeridos
pelas identidades de momentos da construção vetorial. -/
theorem exists_lagrange_moment_coefficients {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (r : ℕ) (node : ι → ℝ)
    (hcard : indices.card = r + 1)
    (hinjective : Set.InjOn node indices) :
    ∃ coefficient : ι → ℝ,
      (∀ q : Fin r,
        (∑ i ∈ indices, coefficient i * node i ^ q.val) = 0) ∧
      (∑ i ∈ indices, coefficient i * node i ^ r) = 1 := by
  refine ⟨Lagrange.nodalWeight indices node, ?_, ?_⟩
  · exact lagrangeNodalWeight_moment_zero indices r node hcard hinjective
  · exact lagrangeNodalWeight_moment_top indices r node hcard hinjective

end PerfisMinimax
