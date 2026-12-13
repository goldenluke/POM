import PerfisMinimax.SolverCertificado

namespace PerfisMinimax

/-!
Replay racional gerado deterministicamente a partir do certificado publicado.
SHA-256 do artefato de origem: `f5a9dedc3011e71bb74ae8c38f45a42e4bb4e75f03bb89a1f20720bebe71636d`.
-/

def publishedReplayData : RationalKernelData 3 3 where
  kernel := ![
    ![((1 : ℚ) / (2 : ℚ)), ((1 : ℚ) / (2 : ℚ)), (0 : ℚ)],
    ![((1 : ℚ) / (2 : ℚ)), (0 : ℚ), ((1 : ℚ) / (2 : ℚ))],
    ![(0 : ℚ), ((1 : ℚ) / (2 : ℚ)), ((1 : ℚ) / (2 : ℚ))]
  ]
  target := ![(0 : ℚ), (0 : ℚ), (1 : ℚ)]
  scale := ![(1 : ℚ), (1 : ℚ), (1 : ℚ)]

def publishedReplayCertificate : RationalMinimaxCertificate 3 3 where
  decoder := ![(0 : ℚ), ((2 : ℚ) / (3 : ℚ)), ((2 : ℚ) / (3 : ℚ))]
  prior := ![((1 : ℚ) / (3 : ℚ)), ((1 : ℚ) / (3 : ℚ)), ((1 : ℚ) / (3 : ℚ))]
  signed := ![
    ![((1 : ℚ) / (6 : ℚ)), ((-1 : ℚ) / (6 : ℚ)), (0 : ℚ)],
    ![((-1 : ℚ) / (6 : ℚ)), (0 : ℚ), ((-1 : ℚ) / (6 : ℚ))],
    ![(0 : ℚ), ((1 : ℚ) / (6 : ℚ)), ((1 : ℚ) / (6 : ℚ))]
  ]
  lower := ((1 : ℚ) / (3 : ℚ))
  upper := ((1 : ℚ) / (3 : ℚ))

theorem publishedReplay_check :
    rationalCertificateChecker publishedReplayData
      publishedReplayCertificate = true := by
  apply (rationalCertificateChecker_eq_true_iff _ _).2
  constructor
  · intro i v
    fin_cases i <;> fin_cases v <;>
      norm_num [publishedReplayData]
  constructor
  · intro i
    fin_cases i <;>
      norm_num [publishedReplayData, Fin.sum_univ_succ]
  constructor
  · intro i
    fin_cases i <;> norm_num [publishedReplayData]
  constructor
  · intro i
    fin_cases i <;> norm_num [publishedReplayCertificate]
  constructor
  · norm_num [publishedReplayCertificate, Fin.sum_univ_succ]
  constructor
  · intro v
    fin_cases v <;>
      norm_num [publishedReplayCertificate, Fin.sum_univ_succ]
  constructor
  · intro i v
    fin_cases i <;> fin_cases v <;>
      norm_num [publishedReplayData, publishedReplayCertificate,
        abs_of_nonneg]
  constructor
  · norm_num [publishedReplayData, publishedReplayCertificate,
      rationalDualValue, Fin.sum_univ_succ]
  constructor
  · intro i
    fin_cases i <;>
      norm_num [publishedReplayData, publishedReplayCertificate,
        rationalRowLoss, Fin.sum_univ_succ, abs_of_nonneg]
  · norm_num [publishedReplayCertificate]

theorem publishedReplay_minimax_exact :
    IsRationalMinimaxValue publishedReplayData (by omega)
      publishedReplayCertificate.upper :=
  rationalCertificateChecker_sound publishedReplayData
    publishedReplayCertificate (by omega) publishedReplay_check

end PerfisMinimax
