import PerfisMinimax.CertificateReplay
import PerfisMinimax.EscalonadorCertificado

namespace PerfisMinimax

/-!
Replay gerado de uma execução Python racional vinculada às fontes por SHA-256.
`certified_runtime.py`=7966da1857a7e9a6126e9011bdfcedf9416d040e504fa3fa7091457d75276d83, `finite_solver_exact.py`=46adeead3c082f6834971c0ba840ea724f62194cd4f7ffb8b9105565233a5f2d, `general_kernel.py`=e466b8c184c0b858941b7701adb3ea40e6ca1ee26307a4035b3f3b1fc83c75bb, `minimax.py`=7c1f6e3cc19d643b0e27ef9bccfc6bc38caa3b6a8ec641e0f7b10d3e3bc94516
-/

def pythonSolverReplayData : RationalKernelData 6 6 where
  kernel := ![
    ![(0 : ℚ), ((1 : ℚ) / (8 : ℚ)), ((1 : ℚ) / (2 : ℚ)), ((1 : ℚ) / (4 : ℚ)), (0 : ℚ), ((1 : ℚ) / (8 : ℚ))],
    ![((3 : ℚ) / (13 : ℚ)), ((1 : ℚ) / (13 : ℚ)), ((1 : ℚ) / (13 : ℚ)), ((5 : ℚ) / (13 : ℚ)), (0 : ℚ), ((3 : ℚ) / (13 : ℚ))],
    ![((3 : ℚ) / (10 : ℚ)), (0 : ℚ), ((1 : ℚ) / (10 : ℚ)), ((1 : ℚ) / (10 : ℚ)), ((1 : ℚ) / (2 : ℚ)), (0 : ℚ)],
    ![((5 : ℚ) / (19 : ℚ)), ((5 : ℚ) / (19 : ℚ)), ((3 : ℚ) / (19 : ℚ)), ((1 : ℚ) / (19 : ℚ)), (0 : ℚ), ((5 : ℚ) / (19 : ℚ))],
    ![((1 : ℚ) / (4 : ℚ)), ((1 : ℚ) / (4 : ℚ)), ((1 : ℚ) / (5 : ℚ)), (0 : ℚ), ((1 : ℚ) / (10 : ℚ)), ((1 : ℚ) / (5 : ℚ))],
    ![((1 : ℚ) / (3 : ℚ)), (0 : ℚ), ((2 : ℚ) / (9 : ℚ)), ((1 : ℚ) / (9 : ℚ)), ((1 : ℚ) / (3 : ℚ)), (0 : ℚ)]
  ]
  target := ![(1 : ℚ), (-3 : ℚ), (-1 : ℚ), (2 : ℚ), (0 : ℚ), (4 : ℚ)]
  scale := ![(2 : ℚ), (2 : ℚ), (2 : ℚ), (2 : ℚ), (1 : ℚ), (3 : ℚ)]

def pythonSolverReplayCertificate : RationalMinimaxCertificate 6 6 where
  decoder := ![((10783 : ℚ) / (17379 : ℚ)), (0 : ℚ), ((178895 : ℚ) / (69516 : ℚ)), ((-175831 : ℚ) / (69516 : ℚ)), ((13451 : ℚ) / (11586 : ℚ)), ((-43891 : ℚ) / (34758 : ℚ))]
  prior := ![((40 : ℚ) / (1931 : ℚ)), ((1963 : ℚ) / (11586 : ℚ)), ((1160 : ℚ) / (5793 : ℚ)), ((665 : ℚ) / (11586 : ℚ)), ((310 : ℚ) / (5793 : ℚ)), ((963 : ℚ) / (1931 : ℚ))]
  signed := ![
    ![(0 : ℚ), ((5 : ℚ) / (3862 : ℚ)), ((-10 : ℚ) / (1931 : ℚ)), ((5 : ℚ) / (1931 : ℚ)), (0 : ℚ), ((5 : ℚ) / (3862 : ℚ))],
    ![((-151 : ℚ) / (7724 : ℚ)), ((-151 : ℚ) / (23172 : ℚ)), ((-151 : ℚ) / (23172 : ℚ)), ((-755 : ℚ) / (23172 : ℚ)), (0 : ℚ), ((-151 : ℚ) / (7724 : ℚ))],
    ![((-58 : ℚ) / (1931 : ℚ)), (0 : ℚ), ((-58 : ℚ) / (5793 : ℚ)), ((58 : ℚ) / (5793 : ℚ)), ((-290 : ℚ) / (5793 : ℚ)), (0 : ℚ)],
    ![((175 : ℚ) / (23172 : ℚ)), ((175 : ℚ) / (23172 : ℚ)), ((-35 : ℚ) / (7724 : ℚ)), ((35 : ℚ) / (23172 : ℚ)), (0 : ℚ), ((175 : ℚ) / (23172 : ℚ))],
    ![((-155 : ℚ) / (11586 : ℚ)), ((-9 : ℚ) / (3862 : ℚ)), ((-62 : ℚ) / (5793 : ℚ)), (0 : ℚ), ((-31 : ℚ) / (5793 : ℚ)), ((62 : ℚ) / (5793 : ℚ))],
    ![((107 : ℚ) / (1931 : ℚ)), (0 : ℚ), ((214 : ℚ) / (5793 : ℚ)), ((107 : ℚ) / (5793 : ℚ)), ((107 : ℚ) / (1931 : ℚ)), (0 : ℚ)]
  ]
  lower := ((8021 : ℚ) / (7724 : ℚ))
  upper := ((8021 : ℚ) / (7724 : ℚ))

theorem pythonSolverReplay_check :
    rationalCertificateChecker pythonSolverReplayData
      pythonSolverReplayCertificate = true := by
  apply (rationalCertificateChecker_eq_true_iff _ _).2
  constructor
  · intro i v
    fin_cases i <;> fin_cases v <;> norm_num [pythonSolverReplayData]
  constructor
  · intro i
    fin_cases i <;>
      norm_num [pythonSolverReplayData, Fin.sum_univ_succ]
  constructor
  · intro i
    fin_cases i <;> norm_num [pythonSolverReplayData]
  constructor
  · intro i
    fin_cases i <;> norm_num [pythonSolverReplayCertificate]
  constructor
  · norm_num [pythonSolverReplayCertificate, Fin.sum_univ_succ]
  constructor
  · intro v
    fin_cases v <;>
      norm_num [pythonSolverReplayCertificate, Fin.sum_univ_succ]
  constructor
  · intro i v
    fin_cases i <;> fin_cases v <;>
      norm_num [pythonSolverReplayData, pythonSolverReplayCertificate,
        abs_of_nonneg]
  constructor
  · norm_num [pythonSolverReplayData, pythonSolverReplayCertificate,
      rationalDualValue, Fin.sum_univ_succ]
  constructor
  · intro i
    fin_cases i <;>
      norm_num [pythonSolverReplayData, pythonSolverReplayCertificate,
        rationalRowLoss, Fin.sum_univ_succ, abs_of_nonneg]
  · norm_num [pythonSolverReplayCertificate]

theorem pythonSolverReplay_minimax_exact :
    IsRationalMinimaxValue pythonSolverReplayData (by omega)
      pythonSolverReplayCertificate.upper :=
  rationalCertificateChecker_sound pythonSolverReplayData
    pythonSolverReplayCertificate (by omega) pythonSolverReplay_check

def pythonRuntimeCandidates : List (Fin 4) := [0, 1, 2, 3]
def pythonRuntimeSurvivors : List (Fin 4) := [0, 1, 3]
def pythonRuntimeLower : Fin 4 → ℚ :=
  ![((1 : ℚ) / 3), ((2 : ℚ) / 5), ((1 : ℚ) / 2), ((1 : ℚ) / 3)]
def pythonRuntimeUpper : Fin 4 → ℚ :=
  ![((1 : ℚ) / 2), ((2 : ℚ) / 5), ((3 : ℚ) / 4), ((1 : ℚ) / 2)]
def pythonRuntimeRisk : Fin 4 → ℚ :=
  ![((5 : ℚ) / 12), ((2 : ℚ) / 5), ((2 : ℚ) / 3), ((1 : ℚ) / 2)]

theorem pythonRuntime_decision_replay :
    bilateralDecision (1 / 3) (1 / 2) (1 / 2) = .refine ∧
    bilateralDecision (2 / 5) (2 / 5) (1 / 2) = .accept ∧
    bilateralDecision (1 / 2) (3 / 4) (1 / 2) = .discard := by
  norm_num [bilateralDecision]

theorem pythonRuntime_survivors_replay :
    executableBilateralSurvivors pythonRuntimeCandidates
      pythonRuntimeLower pythonRuntimeUpper (1 / 2) =
        pythonRuntimeSurvivors := by
  norm_num [executableBilateralSurvivors, bilateralDecision,
    pythonRuntimeCandidates, pythonRuntimeSurvivors,
    pythonRuntimeLower, pythonRuntimeUpper]

theorem pythonRuntime_choice_replay :
    certifiedSchedulerChoice pythonRuntimeSurvivors
      pythonRuntimeLower pythonRuntimeUpper (1 / 15) = some 1 := by
  norm_num [certifiedSchedulerChoice, pythonRuntimeSurvivors,
    pythonRuntimeLower, pythonRuntimeUpper, List.argmin, List.argAux]

theorem pythonRuntime_choice_rejects_smaller_gap :
    certifiedSchedulerChoice pythonRuntimeSurvivors
      pythonRuntimeLower pythonRuntimeUpper (1 / 16) = none := by
  norm_num [certifiedSchedulerChoice, pythonRuntimeSurvivors,
    pythonRuntimeLower, pythonRuntimeUpper, List.argmin, List.argAux]

theorem pythonRuntime_choice_sound :
    ∀ candidate ∈ pythonRuntimeCandidates,
      pythonRuntimeRisk 1 ≤ pythonRuntimeRisk candidate + (1 / 15) := by
  intro candidate hcandidate
  fin_cases candidate <;>
    norm_num [pythonRuntimeRisk]

end PerfisMinimax
