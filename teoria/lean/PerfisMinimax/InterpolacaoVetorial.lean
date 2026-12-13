import PerfisMinimax.HypergrafosPonderados

namespace PerfisMinimax

/-!
Núcleo local da construção vetorial extremal: mínimo ponderado sob uma
restrição afim e passagem das identidades de momentos à relação dos resíduos.
-/

/-- O menor peso de uma família não vazia e não negativa é não negativo. -/
theorem infWeight_nonneg {ι : Type*} (indices : Finset ι)
    (hindices : indices.Nonempty) (weight : ι → ℝ)
    (hweight : ∀ i ∈ indices, 0 ≤ weight i) :
    0 ≤ indices.inf' hindices weight := by
  exact Finset.le_inf' hindices weight hweight

/-- Limite inferior do problema local de norma `L1` com soma afim fixa. -/
theorem weightedL1_affine_lower {ι : Type*} (indices : Finset ι)
    (hindices : indices.Nonempty) (weight z : ι → ℝ)
    (hweight : ∀ i ∈ indices, 0 ≤ weight i)
    (hsum : (∑ i ∈ indices, z i) = -1) :
    indices.inf' hindices weight ≤
      ∑ i ∈ indices, weight i * |z i| := by
  classical
  let minimum := indices.inf' hindices weight
  have hminimum : 0 ≤ minimum :=
    infWeight_nonneg indices hindices weight hweight
  have habs := Finset.abs_sum_le_sum_abs
    (fun i => z i) indices
  have hone : (1 : ℝ) ≤ ∑ i ∈ indices, |z i| := by
    rw [hsum] at habs
    norm_num at habs ⊢
    exact habs
  calc
    indices.inf' hindices weight = minimum * 1 := by simp [minimum]
    _ ≤ minimum * (∑ i ∈ indices, |z i|) :=
      mul_le_mul_of_nonneg_left hone hminimum
    _ = ∑ i ∈ indices, minimum * |z i| := by
      rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ indices, weight i * |z i| := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right
        (Finset.inf'_le weight hi) (abs_nonneg _)

/-- Concentrar a restrição afim num índice de peso mínimo atinge a cota. -/
theorem weightedL1_affine_attained {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (hindices : indices.Nonempty)
    (weight : ι → ℝ) :
    ∃ z : ι → ℝ,
      (∑ i ∈ indices, z i) = -1 ∧
      (∑ i ∈ indices, weight i * |z i|) =
        indices.inf' hindices weight := by
  obtain ⟨minimumIndex, hminimumIndex, hminimum⟩ :=
    Finset.exists_mem_eq_inf' hindices weight
  let z : ι → ℝ := fun i => if i = minimumIndex then -1 else 0
  refine ⟨z, ?_, ?_⟩
  · simp [z, hminimumIndex]
  · rw [hminimum]
    rw [Finset.sum_eq_single minimumIndex]
    · simp [z]
    · intro i hi hne
      simp [z, hne]
    · exact fun hnot => (hnot hminimumIndex).elim

/-- Valor exato do problema local: o mínimo ponderado é o menor peso. -/
theorem weightedL1_affine_minimum_exact {ι : Type*} [DecidableEq ι]
    (indices : Finset ι) (hindices : indices.Nonempty)
    (weight : ι → ℝ) (hweight : ∀ i ∈ indices, 0 ≤ weight i) :
    (∀ z : ι → ℝ, (∑ i ∈ indices, z i) = -1 →
      indices.inf' hindices weight ≤
        ∑ i ∈ indices, weight i * |z i|) ∧
    ∃ z : ι → ℝ,
      (∑ i ∈ indices, z i) = -1 ∧
      (∑ i ∈ indices, weight i * |z i|) =
        indices.inf' hindices weight := by
  exact ⟨fun z hsum =>
    weightedL1_affine_lower indices hindices weight z hweight hsum,
    weightedL1_affine_attained indices hindices weight⟩

/-- As identidades de momentos anulam a parte polinomial de grau menor e
deixam exatamente a restrição afim `-1` sobre os resíduos escalados. -/
theorem lagrange_moments_residual_relation {ι : Type*}
    (indices : Finset ι) (r : ℕ) (node coefficient : ι → ℝ)
    (parameter : Fin r → ℝ)
    (hmoments : ∀ q : Fin r,
      (∑ i ∈ indices, coefficient i * node i ^ q.val) = 0)
    (htop : (∑ i ∈ indices, coefficient i * node i ^ r) = 1) :
    (∑ i ∈ indices, coefficient i *
      ((∑ q : Fin r, parameter q * node i ^ q.val) - node i ^ r)) = -1 := by
  classical
  have hlower :
      (∑ i ∈ indices, coefficient i *
        (∑ q : Fin r, parameter q * node i ^ q.val)) = 0 := by
    calc
      (∑ i ∈ indices, coefficient i *
          (∑ q : Fin r, parameter q * node i ^ q.val)) =
        ∑ i ∈ indices, ∑ q : Fin r,
          coefficient i * (parameter q * node i ^ q.val) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
      _ = ∑ q : Fin r, ∑ i ∈ indices,
          coefficient i * (parameter q * node i ^ q.val) := by
            rw [Finset.sum_comm]
      _ = ∑ q : Fin r, parameter q *
          (∑ i ∈ indices, coefficient i * node i ^ q.val) := by
            apply Finset.sum_congr rfl
            intro q hq
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by simp [hmoments]
  calc
    (∑ i ∈ indices, coefficient i *
      ((∑ q : Fin r, parameter q * node i ^ q.val) - node i ^ r)) =
        (∑ i ∈ indices, coefficient i *
          (∑ q : Fin r, parameter q * node i ^ q.val)) -
        (∑ i ∈ indices, coefficient i * node i ^ r) := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib]
    _ = -1 := by rw [hlower, htop]; ring

/-- Forma direta da relação anterior para os resíduos de interpolação. -/
theorem lagrange_scaled_residual_sum {ι : Type*}
    (indices : Finset ι) (r : ℕ) (node coefficient : ι → ℝ)
    (parameter : Fin r → ℝ)
    (hmoments : ∀ q : Fin r,
      (∑ i ∈ indices, coefficient i * node i ^ q.val) = 0)
    (htop : (∑ i ∈ indices, coefficient i * node i ^ r) = 1) :
    (∑ i ∈ indices,
      coefficient i *
        ((∑ q : Fin r, parameter q * node i ^ q.val) - node i ^ r)) = -1 :=
  lagrange_moments_residual_relation
    indices r node coefficient parameter hmoments htop

end PerfisMinimax
