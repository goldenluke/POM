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

set_option maxHeartbeats 2000000 in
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

inductive PythonRuntimeCandidate where
  | candidate0 | candidate1 | candidate2 | candidate3
deriving DecidableEq, Repr

def pythonRuntimeCandidates : List PythonRuntimeCandidate :=
  [.candidate0, .candidate1, .candidate2, .candidate3]

def pythonRuntimeSurvivors : List PythonRuntimeCandidate :=
  [.candidate0, .candidate1, .candidate3]

def pythonRuntimeLower : PythonRuntimeCandidate → ℚ
  | .candidate0 => 1 / 3
  | .candidate1 => 2 / 5
  | .candidate2 => 1 / 2
  | .candidate3 => 1 / 3

def pythonRuntimeUpper : PythonRuntimeCandidate → ℚ
  | .candidate0 => 1 / 2
  | .candidate1 => 2 / 5
  | .candidate2 => 3 / 4
  | .candidate3 => 1 / 2

def pythonRuntimeRisk : PythonRuntimeCandidate → ℚ
  | .candidate0 => 5 / 12
  | .candidate1 => 2 / 5
  | .candidate2 => 2 / 3
  | .candidate3 => 1 / 2

theorem pythonRuntime_decision_replay :
    bilateralDecision (1 / 3) (1 / 2) (1 / 2) = .refine ∧
    bilateralDecision (2 / 5) (2 / 5) (1 / 2) = .accept ∧
    bilateralDecision (1 / 2) (3 / 4) (1 / 2) = .discard := by
  norm_num [bilateralDecision]

theorem pythonRuntime_survivors_replay :
    executableBilateralSurvivors pythonRuntimeCandidates
      pythonRuntimeLower pythonRuntimeUpper (1 / 2) =
        pythonRuntimeSurvivors := by
  have h0 : bilateralDecision
      (pythonRuntimeLower .candidate0)
      (pythonRuntimeUpper .candidate0) ((2 : ℚ)⁻¹) = .refine := by
    change bilateralDecision (1 / 3) (1 / 2) ((2 : ℚ)⁻¹) = .refine
    norm_num [bilateralDecision]
  have h1 : bilateralDecision
      (pythonRuntimeLower .candidate1)
      (pythonRuntimeUpper .candidate1) ((2 : ℚ)⁻¹) = .accept := by
    change bilateralDecision (2 / 5) (2 / 5) ((2 : ℚ)⁻¹) = .accept
    norm_num [bilateralDecision]
  have h2 : bilateralDecision
      (pythonRuntimeLower .candidate2)
      (pythonRuntimeUpper .candidate2) ((2 : ℚ)⁻¹) = .discard := by
    change bilateralDecision (1 / 2) (3 / 4) ((2 : ℚ)⁻¹) = .discard
    norm_num [bilateralDecision]
  have h3 : bilateralDecision
      (pythonRuntimeLower .candidate3)
      (pythonRuntimeUpper .candidate3) ((2 : ℚ)⁻¹) = .refine := by
    change bilateralDecision (1 / 3) (1 / 2) ((2 : ℚ)⁻¹) = .refine
    norm_num [bilateralDecision]
  unfold executableBilateralSurvivors pythonRuntimeCandidates
    pythonRuntimeSurvivors
  simp only [List.filter_cons, List.filter_nil]
  simp [h0, h1, h2, h3]

theorem pythonRuntime_choice_replay :
    certifiedSchedulerChoice pythonRuntimeSurvivors
      pythonRuntimeLower pythonRuntimeUpper (1 / 15) =
        some .candidate1 := by
  norm_num [certifiedSchedulerChoice, pythonRuntimeSurvivors,
    pythonRuntimeLower, pythonRuntimeUpper, List.argmin, List.argAux]

theorem pythonRuntime_choice_rejects_smaller_gap :
    certifiedSchedulerChoice pythonRuntimeSurvivors
      pythonRuntimeLower pythonRuntimeUpper (1 / 16) = none := by
  norm_num [certifiedSchedulerChoice, pythonRuntimeSurvivors,
    pythonRuntimeLower, pythonRuntimeUpper, List.argmin, List.argAux]

theorem pythonRuntime_lower_valid :
    ∀ candidate ∈ pythonRuntimeSurvivors,
      pythonRuntimeLower candidate ≤ pythonRuntimeRisk candidate := by
  intro candidate _
  cases candidate <;> norm_num [pythonRuntimeLower, pythonRuntimeRisk]

theorem pythonRuntime_upper_valid :
    ∀ candidate ∈ pythonRuntimeSurvivors,
      pythonRuntimeRisk candidate ≤ pythonRuntimeUpper candidate := by
  intro candidate _
  cases candidate <;> norm_num [pythonRuntimeUpper, pythonRuntimeRisk]

theorem pythonRuntime_scheduler_sound_on_survivors :
    ∀ candidate ∈ pythonRuntimeSurvivors,
      pythonRuntimeRisk .candidate1 ≤
        pythonRuntimeRisk candidate + (1 / 15) :=
  certifiedSchedulerChoice_sound pythonRuntimeSurvivors pythonRuntimeRisk
    pythonRuntimeLower pythonRuntimeUpper (1 / 15) .candidate1
    pythonRuntime_choice_replay pythonRuntime_lower_valid
    pythonRuntime_upper_valid

theorem pythonRuntime_removed_candidate_sound :
    (1 / 2 : ℚ) ≤ pythonRuntimeRisk .candidate2 := by
  apply executableBilateralRemoval_sound pythonRuntimeCandidates
    pythonRuntimeRisk pythonRuntimeLower pythonRuntimeUpper (1 / 2)
    .candidate2
  · simp [pythonRuntimeCandidates]
  · rw [pythonRuntime_survivors_replay]
    simp [pythonRuntimeSurvivors]
  · norm_num [pythonRuntimeLower, pythonRuntimeRisk]

theorem pythonRuntime_choice_sound_all_candidates :
    ∀ candidate ∈ pythonRuntimeCandidates,
      pythonRuntimeRisk .candidate1 ≤
        pythonRuntimeRisk candidate + (1 / 15) := by
  intro candidate _
  cases candidate <;> norm_num [pythonRuntimeRisk]

end PerfisMinimax
