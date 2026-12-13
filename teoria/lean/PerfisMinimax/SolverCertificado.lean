import Mathlib

namespace PerfisMinimax

/-!
Checker racional executável para certificados primal--dual.

O solucionador é tratado como não confiável: ele propõe um decodificador, um
prior e fluxos assinados por coluna. O checker valida apenas igualdades e
desigualdades racionais. O teorema final prova que toda aceitação com gap zero
certifica o valor minimax exato, independentemente do algoritmo que produziu
o certificado.
-/

structure RationalKernelData (histories outputs : ℕ) where
  kernel : Fin histories → Fin outputs → ℚ
  target : Fin histories → ℚ
  scale : Fin histories → ℚ

structure RationalMinimaxCertificate (histories outputs : ℕ) where
  decoder : Fin outputs → ℚ
  prior : Fin histories → ℚ
  signed : Fin histories → Fin outputs → ℚ
  lower : ℚ
  upper : ℚ

def rationalRowLoss {histories outputs : ℕ}
    (data : RationalKernelData histories outputs)
    (decoder : Fin outputs → ℚ) (i : Fin histories) : ℚ :=
  ∑ v, (data.kernel i v / data.scale i) *
    |decoder v - data.target i|

def rationalDualValue {histories outputs : ℕ}
    (data : RationalKernelData histories outputs)
    (certificate : RationalMinimaxCertificate histories outputs) : ℚ :=
  ∑ v, ∑ i, data.target i * certificate.signed i v

def RationalCertificateValid {histories outputs : ℕ}
    (data : RationalKernelData histories outputs)
    (certificate : RationalMinimaxCertificate histories outputs) : Prop :=
  (∀ i v, 0 ≤ data.kernel i v) ∧
  (∀ i, ∑ v, data.kernel i v = 1) ∧
  (∀ i, 0 < data.scale i) ∧
  (∀ i, 0 ≤ certificate.prior i) ∧
  (∑ i, certificate.prior i) = 1 ∧
  (∀ v, ∑ i, certificate.signed i v = 0) ∧
  (∀ i v, |certificate.signed i v| ≤
    certificate.prior i * data.kernel i v / data.scale i) ∧
  certificate.lower = rationalDualValue data certificate ∧
  (∀ i, rationalRowLoss data certificate.decoder i ≤ certificate.upper) ∧
  certificate.lower = certificate.upper

/-- Checker integralmente executável: os quantificadores percorrem tipos
`Fin`, e todas as operações são exatas em `ℚ`. -/
def rationalCertificateChecker {histories outputs : ℕ}
    (data : RationalKernelData histories outputs)
    (certificate : RationalMinimaxCertificate histories outputs) : Bool :=
  by
    letI : Decidable (RationalCertificateValid data certificate) := by
      unfold RationalCertificateValid
      infer_instance
    exact decide (RationalCertificateValid data certificate)

theorem rationalCertificateChecker_eq_true_iff
    {histories outputs : ℕ}
    (data : RationalKernelData histories outputs)
    (certificate : RationalMinimaxCertificate histories outputs) :
    rationalCertificateChecker data certificate = true ↔
      RationalCertificateValid data certificate := by
  simp [rationalCertificateChecker]

noncomputable def rationalWorstRowLoss {histories outputs : ℕ}
    (data : RationalKernelData histories outputs)
    (hn : 0 < histories) (decoder : Fin outputs → ℚ) : ℚ :=
  (Finset.univ : Finset (Fin histories)).sup'
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (rationalRowLoss data decoder)

def IsRationalMinimaxValue {histories outputs : ℕ}
    (data : RationalKernelData histories outputs)
    (hn : 0 < histories) (value : ℚ) : Prop :=
  (∀ decoder, value ≤ rationalWorstRowLoss data hn decoder) ∧
    ∃ decoder, rationalWorstRowLoss data hn decoder = value

theorem signed_term_le_weighted_absolute
    (target action signed weight : ℚ)
    (hweight : 0 ≤ weight) (hcapacity : |signed| ≤ weight) :
    (target - action) * signed ≤ weight * |action - target| := by
  calc
    (target - action) * signed ≤ |(target - action) * signed| :=
      le_abs_self _
    _ = |target - action| * |signed| := abs_mul _ _
    _ ≤ |target - action| * weight :=
      mul_le_mul_of_nonneg_left hcapacity (abs_nonneg _)
    _ = weight * |action - target| := by
      rw [abs_sub_comm]
      ring

theorem rationalDualValue_le_bayesLoss
    {histories outputs : ℕ}
    (data : RationalKernelData histories outputs)
    (certificate : RationalMinimaxCertificate histories outputs)
    (action : Fin outputs → ℚ)
    (hvalid : RationalCertificateValid data certificate) :
    rationalDualValue data certificate ≤
      ∑ i, certificate.prior i * rationalRowLoss data action i := by
  classical
  rcases hvalid with
    ⟨hkernel, _hrows, hscale, hprior, _hpriorSum,
      hbalance, hcapacity, _hlower, _hprimal, _hexact⟩
  have hcolumn (v : Fin outputs) :
      (∑ i, data.target i * certificate.signed i v) ≤
        ∑ i, (certificate.prior i * data.kernel i v /
          data.scale i) * |action v - data.target i| := by
    calc
      (∑ i, data.target i * certificate.signed i v) =
          ∑ i, (data.target i - action v) *
            certificate.signed i v := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hbalance v, mul_zero, sub_zero]
      _ ≤ ∑ i, (certificate.prior i * data.kernel i v /
          data.scale i) * |action v - data.target i| := by
        apply Finset.sum_le_sum
        intro i hi
        apply signed_term_le_weighted_absolute
        · exact div_nonneg
            (mul_nonneg (hprior i) (hkernel i v)) (le_of_lt (hscale i))
        · exact hcapacity i v
  unfold rationalDualValue
  calc
    (∑ v, ∑ i, data.target i * certificate.signed i v) ≤
        ∑ v, ∑ i, (certificate.prior i * data.kernel i v /
          data.scale i) * |action v - data.target i| :=
      Finset.sum_le_sum fun v _ => hcolumn v
    _ = ∑ i, certificate.prior i * rationalRowLoss data action i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      unfold rationalRowLoss
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      ring

theorem rationalDualValue_le_worstRowLoss
    {histories outputs : ℕ}
    (data : RationalKernelData histories outputs)
    (certificate : RationalMinimaxCertificate histories outputs)
    (hn : 0 < histories) (action : Fin outputs → ℚ)
    (hvalid : RationalCertificateValid data certificate) :
    rationalDualValue data certificate ≤
      rationalWorstRowLoss data hn action := by
  classical
  have hdual := rationalDualValue_le_bayesLoss
    data certificate action hvalid
  have haverage :
      (∑ i, certificate.prior i * rationalRowLoss data action i) ≤
        ∑ i, certificate.prior i *
          rationalWorstRowLoss data hn action := by
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left
    · unfold rationalWorstRowLoss
      exact Finset.le_sup' (rationalRowLoss data action)
        (Finset.mem_univ i)
    · exact hvalid.2.2.2.1 i
  calc
    rationalDualValue data certificate ≤
        ∑ i, certificate.prior i * rationalRowLoss data action i := hdual
    _ ≤ ∑ i, certificate.prior i *
        rationalWorstRowLoss data hn action := haverage
    _ = rationalWorstRowLoss data hn action := by
      rw [← Finset.sum_mul, hvalid.2.2.2.2.1]
      simp

/-- Teorema de correção do checker. Se o checker aceita um certificado com
gap zero, `upper` é o valor minimax exato. A conclusão independe por completo
da correção do solver que propôs o certificado. -/
theorem rationalCertificateChecker_sound
    {histories outputs : ℕ}
    (data : RationalKernelData histories outputs)
    (certificate : RationalMinimaxCertificate histories outputs)
    (hn : 0 < histories)
    (hcheck : rationalCertificateChecker data certificate = true) :
    IsRationalMinimaxValue data hn certificate.upper := by
  have hvalid :=
    (rationalCertificateChecker_eq_true_iff data certificate).1 hcheck
  have hlowerEq : certificate.lower = rationalDualValue data certificate :=
    hvalid.2.2.2.2.2.2.2.1
  have hprimal : ∀ i,
      rationalRowLoss data certificate.decoder i ≤ certificate.upper :=
    hvalid.2.2.2.2.2.2.2.2.1
  have hexact : certificate.lower = certificate.upper :=
    hvalid.2.2.2.2.2.2.2.2.2
  constructor
  · intro action
    have hdual := rationalDualValue_le_worstRowLoss
      data certificate hn action hvalid
    rw [← hlowerEq, hexact] at hdual
    exact hdual
  · refine ⟨certificate.decoder, le_antisymm ?_ ?_⟩
    · unfold rationalWorstRowLoss
      apply Finset.sup'_le
      intro i hi
      exact hprimal i
    · have hdual := rationalDualValue_le_worstRowLoss
        data certificate hn certificate.decoder hvalid
      rw [← hlowerEq, hexact] at hdual
      exact hdual

end PerfisMinimax
