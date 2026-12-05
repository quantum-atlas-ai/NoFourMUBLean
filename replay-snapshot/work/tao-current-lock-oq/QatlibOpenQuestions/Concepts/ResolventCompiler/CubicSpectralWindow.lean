import QatlibOpenQuestions.Concepts.ResolventCompiler.CubicHermitianResponse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-!
Generic candidate retained in this OQ source PR. Continuous functional calculus
is proof-only; no spectral data are circuit inputs. These results do not yet
connect the finite inverse-series truncation, merged coefficient table or the
original CARE chain. Known macros retain their public-implementation costs.
-/
set_option autoImplicit false
namespace Qatlib.CubicSpectralWindowCandidate
open Matrix CubicHermitianResponseCandidate
open scoped Matrix.Norms.L2Operator

theorem arcsin_small_nonneg (x : ℝ) (h0 : 0 ≤ x) (hx : x ≤ 17/1024) :
    Real.arcsin x ≤ (33/32)*x := by
  by_cases hz : x=0
  · simp [hz]
  have hp : 0 < x := lt_of_le_of_ne h0 (Ne.symm hz)
  have hy0 : 0 < (33/32 : ℝ)*x := by positivity
  have hy1 : (33/32 : ℝ)*x ≤ 1 := by linarith
  have hs := Real.sin_gt_sub_cube hy0
  have hsq : ((33/32 : ℝ)*x)^2 ≤ 1/16 := by nlinarith [sq_nonneg ((33/32 : ℝ)*x)]
  have hc := mul_le_mul_of_nonneg_right hsq hy0.le
  have hsin : x ≤ Real.sin ((33/32)*x) := by nlinarith
  apply (Real.arcsin_le_iff_le_sin ⟨by linarith,by linarith⟩
    ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩).mpr hsin

theorem abs_arcsin_small (x : ℝ) (hx : |x| ≤ 17/1024) :
    |Real.arcsin x| ≤ (33/32)*|x| := by
  by_cases h0 : 0 ≤ x
  · rw [abs_of_nonneg h0] at hx ⊢
    rw [abs_of_nonneg (Real.arcsin_nonneg.mpr h0)]
    exact arcsin_small_nonneg x h0 hx
  · have hn : 0 ≤ -x := by linarith
    have ha : |x| = -x := abs_of_neg (lt_of_not_ge h0)
    have hh := arcsin_small_nonneg (-x) hn (by simpa only [ha] using hx)
    rw [Real.arcsin_neg] at hh
    rw [ha,abs_of_nonpos (Real.arcsin_nonpos.mpr (by linarith))]
    exact hh

theorem no_fold_window (K κ x : ℝ) (hK : 0 < K) (hκ : 32 ≤ κ)
    (hr : (32/65 : ℝ) ≤ κ/K) (hx : κ*|x| ≤ 17/32) :
    |x| ≤ 17/1024 ∧ |K*Real.arcsin x| ≤ 9/8 ∧ |K*Real.arcsin x| < Real.pi/2 := by
  have ha : 0 ≤ |x| := abs_nonneg x
  have hsmall : |x| ≤ 17/1024 := by nlinarith
  have hratio := (le_div_iff₀ hK).mp hr
  have hKx : K*|x| ≤ 1105/1024 := by
    have hh := mul_le_mul_of_nonneg_right hratio ha
    nlinarith
  have hasin := mul_le_mul_of_nonneg_left (abs_arcsin_small x hsmall) hK.le
  rw [abs_mul,abs_of_pos hK]
  refine ⟨hsmall,?_,?_⟩
  · nlinarith
  · nlinarith [Real.pi_gt_three]

theorem sin_nine_eighths : Real.sin (9/8 : ℝ) < 15/16 := by
  let x : ℝ := Real.pi/2-9/8
  have hx : 3/8 < x := by dsimp [x]; linarith [Real.pi_gt_three]
  have hc := Real.cos_le_one_div_sqrt_sq_add_one
    (show -(3*Real.pi/2) ≤ x by dsimp [x]; linarith [Real.pi_gt_three])
    (show x ≤ 3*Real.pi/2 by dsimp [x]; linarith [Real.pi_gt_three])
  have he : Real.cos x=Real.sin (9/8 : ℝ) := by
    dsimp [x]
    rw [Real.cos_pi_div_two_sub]
  rw [he] at hc
  have hs0 : 0 < Real.sqrt (x^2+1) := Real.sqrt_pos_of_pos (by positivity)
  have hs := Real.sq_sqrt (show 0 ≤ x^2+1 by positivity)
  have hlo : (16/15 : ℝ) < Real.sqrt (x^2+1) := by nlinarith
  exact hc.trans_lt ((div_lt_iff₀ hs0).mpr (by linarith))

theorem sin_window (y : ℝ) (hy : |y| ≤ 9/8) : |Real.sin y| ≤ 15/16 := by
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_gt_three])]
  exact (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [abs_nonneg y,Real.pi_gt_three])
    (by linarith [Real.pi_gt_three]) hy).trans sin_nine_eighths.le

noncomputable def inverseResponse (K κ y : ℝ) : ℝ := κ*Real.sin (Real.arcsin y/K)

theorem inverseResponse_continuous (K κ : ℝ) : Continuous (inverseResponse K κ) :=
  continuous_const.mul (Real.continuous_sin.comp (Real.continuous_arcsin.div_const K))

theorem inverseResponse_sin (K κ x : ℝ) (hK : 0 < K) (hκ : 32 ≤ κ)
    (hr : (32/65 : ℝ) ≤ κ/K) (hx : κ*|x| ≤ 17/32) :
    inverseResponse K κ (Real.sin (K*Real.arcsin x))=κ*x := by
  have hw := no_fold_window K κ x hK hκ hr hx
  have hpi := abs_lt.mp hw.2.2
  rw [inverseResponse,Real.arcsin_sin hpi.1.le hpi.2.le,mul_div_cancel_left₀ _ hK.ne']
  rw [Real.sin_arcsin (by linarith [(abs_le.mp hw.1).1])
    (by linarith [(abs_le.mp hw.1).2])]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Uniform spectral window for the actual cubic response, with no spectral
data supplied to the algorithm. -/
theorem matrixIter_window (A : Matrix I I ℂ) (hA : A.IsHermitian) (n : ℕ)
    (κ : ℝ) (hκ : 32 ≤ κ) (hr : (32/65 : ℝ) ≤ κ/(3 : ℝ)^n)
    (hAn : κ*‖A‖ ≤ 17/32) : ‖matrixIter A n‖ ≤ 15/16 := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have hself : IsSelfAdjoint A := hA
  have hn : ‖A‖ ≤ 1 := by nlinarith [norm_nonneg A]
  rw [matrixIter_sin A hA hn]
  apply norm_cfc_le (by norm_num)
  intro x hx
  have hs : |x| ≤ ‖A‖ := by
    simpa only [Real.norm_eq_abs] using
      IsometricContinuousFunctionalCalculus.norm_spectrum_le A hx hself
  have hpaid : κ*|x| ≤ 17/32 :=
    (mul_le_mul_of_nonneg_left hs (by linarith)).trans hAn
  simpa only [Real.norm_eq_abs] using sin_window _
    (no_fold_window ((3 : ℝ)^n) κ x (by positivity) hκ hr hpaid).2.1

/-- Proof-only exact inverse of the amplified Hermitian compression. A finite
coefficient truncation still needs the separate series identity and tail proof. -/
theorem inverseResponse_matrixIter (A : Matrix I I ℂ) (hA : A.IsHermitian) (n : ℕ)
    (κ : ℝ) (hκ : 32 ≤ κ) (hr : (32/65 : ℝ) ≤ κ/(3 : ℝ)^n)
    (hAn : κ*‖A‖ ≤ 17/32) :
    cfc (inverseResponse ((3 : ℝ)^n) κ) (matrixIter A n)=κ • A := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have hself : IsSelfAdjoint A := hA
  have hn : ‖A‖ ≤ 1 := by nlinarith [norm_nonneg A]
  let f : ℝ → ℝ := fun x => Real.sin ((3 : ℝ)^n*Real.arcsin x)
  have hf : Continuous f := Real.continuous_sin.comp (Real.continuous_arcsin.const_mul _)
  rw [matrixIter_sin A hA hn,
    ← cfc_comp (inverseResponse ((3 : ℝ)^n) κ) f A hself
      (inverseResponse_continuous _ _).continuousOn hf.continuousOn,
    ← cfc_const_mul_id κ A hself]
  apply cfc_congr
  intro x hx
  have hs : |x| ≤ ‖A‖ := by
    simpa only [Real.norm_eq_abs] using
      IsometricContinuousFunctionalCalculus.norm_spectrum_le A hx hself
  exact inverseResponse_sin _ κ x (by positivity) hκ hr
    ((mul_le_mul_of_nonneg_left hs (by linarith)).trans hAn)

#print axioms no_fold_window
#print axioms sin_window
#print axioms matrixIter_window
#print axioms inverseResponse_matrixIter
end Qatlib.CubicSpectralWindowCandidate
