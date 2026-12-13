import PerfisMinimax.EstimacaoEmpirica

namespace PerfisMinimax

/-!
Replay gerado deterministicamente de dois artefatos congelados.
SHA-256 disponibilidade: `3a12d63760c9baf3858671dd1c1480409a83aa85281ea1d35ca898e2f49b5899`.
SHA-256 benchmark externo: `6c3383fb82863415e50b9841a9776a0843ddbe6da301c13c0b363d1d45069c7f`.
-/

def publishedMaskCounts : Fin 5 → ℕ := ![3, 1, 1, 2, 18]

theorem publishedMaskCounts_total :
    (∑ mask, publishedMaskCounts mask) = 25 := by
  norm_num [publishedMaskCounts, Fin.sum_univ_succ]

theorem publishedEmpiricalDistribution_normalized :
    (∑ mask, empiricalMass publishedMaskCounts 25 mask) = 1 :=
  empiricalMass_sum_one publishedMaskCounts 25
    (by omega) publishedMaskCounts_total

theorem publishedCollectiveExcess_positive :
    (0 : ℚ) < ((3 : ℚ) / (2875 : ℚ)) ∧
      ((26 : ℚ) / (2875 : ℚ)) -
        ((1 : ℚ) / (125 : ℚ)) =
          ((3 : ℚ) / (2875 : ℚ)) := by
  norm_num

def baselineTiming0 : Fin 3 → ℕ := ![2321853322, 2292499963, 2341746317]
def screeningTiming0 : Fin 3 → ℕ := ![6496752186, 6446563397, 6410279466]
def baselineTiming1 : Fin 3 → ℕ := ![3665336608, 3734265522, 3725618170]
def screeningTiming1 : Fin 3 → ℕ := ![10484076205, 10359215449, 10438962418]
def baselineTiming2 : Fin 3 → ℕ := ![4465643208, 4409208661, 4470640046]
def screeningTiming2 : Fin 3 → ℕ := ![12665022872, 12403510630, 12399705705]

/-- Dataset congelado: `synthetic`. -/
theorem timingReplay0 :
    medianThree (baselineTiming0 0) (baselineTiming0 1)
        (baselineTiming0 2) = 2321853322 ∧
      medianThree (screeningTiming0 0) (screeningTiming0 1)
        (screeningTiming0 2) = 6446563397 := by
  change medianThree 2321853322 2292499963 2341746317 =
      2321853322 ∧
    medianThree 6496752186 6446563397 6410279466 =
      6446563397
  norm_num [medianThree]

/-- Dataset congelado: `diabetes`. -/
theorem timingReplay1 :
    medianThree (baselineTiming1 0) (baselineTiming1 1)
        (baselineTiming1 2) = 3725618170 ∧
      medianThree (screeningTiming1 0) (screeningTiming1 1)
        (screeningTiming1 2) = 10438962418 := by
  change medianThree 3665336608 3734265522 3725618170 =
      3725618170 ∧
    medianThree 10484076205 10359215449 10438962418 =
      10438962418
  norm_num [medianThree]

/-- Dataset congelado: `digits`. -/
theorem timingReplay2 :
    medianThree (baselineTiming2 0) (baselineTiming2 1)
        (baselineTiming2 2) = 4465643208 ∧
      medianThree (screeningTiming2 0) (screeningTiming2 1)
        (screeningTiming2 2) = 12403510630 := by
  change medianThree 4465643208 4409208661 4470640046 =
      4465643208 ∧
    medianThree 12665022872 12403510630 12399705705 =
      12403510630
  norm_num [medianThree]

end PerfisMinimax
