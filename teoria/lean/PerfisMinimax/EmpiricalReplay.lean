import PerfisMinimax.EstimacaoEmpirica

namespace PerfisMinimax

/-!
Replay gerado deterministicamente de dois artefatos congelados.
SHA-256 disponibilidade: `bb0cd937e61c0dfb7162f2431d9b24bde03454bec776ae50443510077006b3c5`.
SHA-256 benchmark externo: `663bb186fca37b2abba4f40a2f09421cd76c6ae078e283404e2704ef481e963a`.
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

def baselineTiming0 : Fin 3 → ℕ := ![2527067137, 2484128238, 2510157181]
def screeningTiming0 : Fin 3 → ℕ := ![6865298355, 6803862355, 6951648461]
def baselineTiming1 : Fin 3 → ℕ := ![3877277859, 3911295142, 3894767901]
def screeningTiming1 : Fin 3 → ℕ := ![10799167506, 10800245980, 10809029103]
def baselineTiming2 : Fin 3 → ℕ := ![4572375717, 4604238827, 4573534001]
def screeningTiming2 : Fin 3 → ℕ := ![12895941343, 12900082633, 13023772712]

/-- Dataset congelado: `synthetic`. -/
theorem timingReplay0 :
    medianThree (baselineTiming0 0) (baselineTiming0 1)
        (baselineTiming0 2) = 2510157181 ∧
      medianThree (screeningTiming0 0) (screeningTiming0 1)
        (screeningTiming0 2) = 6865298355 := by
  change medianThree 2527067137 2484128238 2510157181 =
      2510157181 ∧
    medianThree 6865298355 6803862355 6951648461 =
      6865298355
  norm_num [medianThree]

/-- Dataset congelado: `diabetes`. -/
theorem timingReplay1 :
    medianThree (baselineTiming1 0) (baselineTiming1 1)
        (baselineTiming1 2) = 3894767901 ∧
      medianThree (screeningTiming1 0) (screeningTiming1 1)
        (screeningTiming1 2) = 10800245980 := by
  change medianThree 3877277859 3911295142 3894767901 =
      3894767901 ∧
    medianThree 10799167506 10800245980 10809029103 =
      10800245980
  norm_num [medianThree]

/-- Dataset congelado: `digits`. -/
theorem timingReplay2 :
    medianThree (baselineTiming2 0) (baselineTiming2 1)
        (baselineTiming2 2) = 4573534001 ∧
      medianThree (screeningTiming2 0) (screeningTiming2 1)
        (screeningTiming2 2) = 12900082633 := by
  change medianThree 4572375717 4604238827 4573534001 =
      4573534001 ∧
    medianThree 12895941343 12900082633 13023772712 =
      12900082633
  norm_num [medianThree]

end PerfisMinimax
