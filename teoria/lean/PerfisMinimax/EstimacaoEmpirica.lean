import Mathlib

namespace PerfisMinimax

/-!
Contrato formal da estimação empírica de kernels.

As contagens observadas são normalizadas exatamente em `ℚ`. Uma função de
observação congelada empurra a distribuição das falhas para o alfabeto da
representação. Os teoremas provam não negatividade e soma unitária de cada
linha, sem hipóteses probabilísticas adicionais e sem consultar alvos.
-/

def empiricalMass {M : Type*} [Fintype M]
    (count : M → ℕ) (total : ℕ) (mask : M) : ℚ :=
  count mask / total

theorem empiricalMass_nonnegative {M : Type*} [Fintype M]
    (count : M → ℕ) (total : ℕ) (mask : M) :
    0 ≤ empiricalMass count total mask := by
  exact div_nonneg (by positivity) (by positivity)

theorem empiricalMass_sum_one {M : Type*} [Fintype M]
    (count : M → ℕ) (total : ℕ)
    (htotal : 0 < total) (hcount : (∑ mask, count mask) = total) :
    (∑ mask, empiricalMass count total mask) = 1 := by
  unfold empiricalMass
  rw [← Finset.sum_div, ← Nat.cast_sum, hcount]
  exact div_self (by exact_mod_cast (ne_of_gt htotal))

/-- Pushforward de uma distribuição de máscaras por um codec congelado. A
função `observe` recebe apenas histórico e máscara; alvos não são argumentos
do estimador. -/
def empiricalPushforwardKernel {I M V : Type*}
    [Fintype M] [Fintype V] [DecidableEq V]
    (mass : M → ℚ) (observe : I → M → V) (i : I) (v : V) : ℚ :=
  ∑ mask, if observe i mask = v then mass mask else 0

theorem empiricalPushforwardKernel_nonnegative {I M V : Type*}
    [Fintype M] [Fintype V] [DecidableEq V]
    (mass : M → ℚ) (observe : I → M → V)
    (hmass : ∀ mask, 0 ≤ mass mask) (i : I) (v : V) :
    0 ≤ empiricalPushforwardKernel mass observe i v := by
  unfold empiricalPushforwardKernel
  exact Finset.sum_nonneg fun mask _ => by
    split_ifs
    · exact hmass mask
    · exact le_rfl

theorem empiricalPushforwardKernel_row_sum {I M V : Type*}
    [Fintype M] [Fintype V] [DecidableEq V]
    (mass : M → ℚ) (observe : I → M → V)
    (hmass : (∑ mask, mass mask) = 1) (i : I) :
    (∑ v, empiricalPushforwardKernel mass observe i v) = 1 := by
  unfold empiricalPushforwardKernel
  rw [Finset.sum_comm]
  calc
    (∑ mask, ∑ v, if observe i mask = v then mass mask else 0) =
        ∑ mask, mass mask := by
      apply Finset.sum_congr rfl
      intro mask hmask
      simp
    _ = 1 := hmass

/-- O estimador por contagens seguido do codec congelado produz um kernel
estocástico exato. -/
theorem empiricalCountKernel_isStochastic {I M V : Type*}
    [Fintype M] [Fintype V] [DecidableEq V]
    (count : M → ℕ) (total : ℕ) (observe : I → M → V)
    (htotal : 0 < total) (hcount : (∑ mask, count mask) = total) :
    (∀ i v, 0 ≤ empiricalPushforwardKernel
      (empiricalMass count total) observe i v) ∧
    ∀ i, (∑ v, empiricalPushforwardKernel
      (empiricalMass count total) observe i v) = 1 := by
  constructor
  · intro i v
    exact empiricalPushforwardKernel_nonnegative
      (empiricalMass count total) observe
      (empiricalMass_nonnegative count total) i v
  · intro i
    exact empiricalPushforwardKernel_row_sum
      (empiricalMass count total) observe
      (empiricalMass_sum_one count total htotal hcount) i

/-- Uma medição de relógio é válida quando o instante final não precede o
inicial. O tempo decorrido é então a diferença exata dos contadores. -/
structure TimingObservation where
  started : ℕ
  finished : ℕ

def TimingObservation.Valid (observation : TimingObservation) : Prop :=
  observation.started ≤ observation.finished

def TimingObservation.elapsed (observation : TimingObservation) : ℕ :=
  observation.finished - observation.started

theorem TimingObservation.started_add_elapsed
    (observation : TimingObservation) (hvalid : observation.Valid) :
    observation.started + observation.elapsed = observation.finished := by
  exact Nat.add_sub_of_le hvalid

/-- Mediana executável de três repetições, usada pelos benchmarks congelados. -/
def medianThree (a b c : ℕ) : ℕ :=
  max (min a b) (min (max a b) c)

theorem medianThree_mem (a b c : ℕ) :
    medianThree a b c = a ∨ medianThree a b c = b ∨
      medianThree a b c = c := by
  simp only [medianThree, min_def, max_def]
  split_ifs <;> omega

theorem medianThree_between (a b c : ℕ) :
    min a (min b c) ≤ medianThree a b c ∧
      medianThree a b c ≤ max a (max b c) := by
  simp only [medianThree, min_def, max_def]
  split_ifs <;> omega

end PerfisMinimax
