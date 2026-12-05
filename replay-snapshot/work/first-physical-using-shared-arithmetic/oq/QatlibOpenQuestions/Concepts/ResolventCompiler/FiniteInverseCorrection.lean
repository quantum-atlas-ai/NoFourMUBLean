import QatlibOpenQuestions.Concepts.ResolventCompiler.PositiveInverseIdentity
import QatlibOpenQuestions.Concepts.ResolventCompiler.CalibratedCubicBody
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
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
OQ source-PR candidate. Rational coefficients come from the actual finite
calibration. Series, CFC and Polynomial values here are proof objects, not
extra executable gates. The merged finite LCU and final direct primitive
consumer remain separate obligations; original-unit scope is unchanged.
-/
set_option autoImplicit false
namespace Qatlib.FiniteInverseCorrectionCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Finset
open GainCalibrationCandidate PositiveCorrectionSeriesCandidate PositiveInverseIdentityCandidate
open CubicSpectralWindowCandidate CalibratedCubicBodyCandidate ActualSymmetrizationCandidate
open scoped BigOperators
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable def correctionPolyQ (γ : ℚ) (J : ℕ) : Polynomial ℚ :=
  ∑ n ∈ range (J+1),Polynomial.C (actualCoeff γ n)*Polynomial.X^(2*n+1)

noncomputable def correctionPoly (γ : ℚ) (J : ℕ) : Polynomial ℝ :=
  ∑ n ∈ range (J+1),Polynomial.C (coeff γ n)*Polynomial.X^(2*n+1)

theorem correctionPoly_cast (γ : ℚ) (J : ℕ) :
    (correctionPolyQ γ J).map (algebraMap ℚ ℝ)=correctionPoly γ J := by
  simp [correctionPolyQ,correctionPoly,coeff,Polynomial.map_sum]

theorem correctionPoly_eval (γ : ℚ) (J : ℕ) (x : ℝ) :
    (correctionPoly γ J).eval x=truncation γ J x := by
  simp [correctionPoly,truncation,Polynomial.eval_finsetSum]

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def correctionMatrix (γ : ℚ) (J : ℕ) (B : Matrix I I ℂ) : Matrix I I ℂ :=
  Polynomial.aeval B (correctionPoly γ J)

theorem correctionMatrix_hermitian (γ : ℚ) (J : ℕ) (B : Matrix I I ℂ) (hB : B.IsHermitian) :
    (correctionMatrix γ J B).IsHermitian := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have hself : IsSelfAdjoint B := hB
  rw [correctionMatrix,← cfc_polynomial (correctionPoly γ J) B hself]
  exact IsSelfAdjoint.cfc

theorem correctionMatrix_error (γ : ℚ) (hγ : 1 ≤ γ) (J : ℕ)
    (B : Matrix I I ℂ) (hB : B.IsHermitian) (hBn : ‖B‖ ≤ 15/16) :
    ‖correctionMatrix γ J B-cfc (inverseResponse (loopDegree γ) (effectiveGain γ)) B‖ ≤
      (15/16 : ℝ)^(2*J+3) := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have hself : IsSelfAdjoint B := hB
  rw [correctionMatrix,← cfc_polynomial (correctionPoly γ J) B hself,
    ← cfc_sub (correctionPoly γ J).eval (inverseResponse (loopDegree γ) (effectiveGain γ)) B]
  apply norm_cfc_le (by positivity)
  intro x hx
  have hxs : |x| ≤ 15/16 := by
    simpa only [Real.norm_eq_abs] using
      (IsometricContinuousFunctionalCalculus.norm_spectrum_le B hx hself).trans hBn
  simpa only [Real.norm_eq_abs,correctionPoly_eval] using! inverse_truncation_error γ hγ J x hxs

def correctionOrder (p : ℕ) : ℕ := 8*p+39

theorem correction_tail_budget (p : ℕ) :
    (15/16 : ℝ)^(2*correctionOrder p+3) ≤ (1/2 : ℝ)^p/32 := by
  have h16 : (15/16 : ℝ)^16 ≤ 1/2 := by norm_num
  calc
    _ ≤ (15/16 : ℝ)^(16*(p+5)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [correctionOrder]; omega)
    _ = ((15/16 : ℝ)^16)^(p+5) := pow_mul _ _ _
    _ ≤ (1/2 : ℝ)^(p+5) := pow_le_pow_left₀ (by positivity) h16 _
    _ = _ := by rw [pow_add]; norm_num; ring

variable {H : Type} [Fintype H] [DecidableEq H]

noncomputable def actualBlock (γ : ℚ) (O : Matrix H H ℂ) (F : Matrix H I ℂ) : Matrix I I ℂ :=
  compress (scaleEightFrame (tagFrame false F))
    (evaluate (TensorGate (1 : Matrix Bool Bool ℂ) (controlOracle O)) (rawBody γ F))
    (scaleEightFrame (tagFrame false F))

/-- The finite polynomial is evaluated on the compression of the actual raw
source program. This is the mathematical target for the next merged LCU;
it is not supplied as an extra gate or oracle. -/
theorem actual_corrected_generator (γ : ℚ) (hγ : 1 ≤ γ) (p : ℕ)
    (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (F : Matrix H I ℂ) (hF : IsIsometry F)
    (T : Matrix I I ℂ) (hT : T.IsHermitian) (hTn : ‖T‖ ≤ 1/2)
    (hbias : ‖(γ : ℝ) • compress F O F-T‖ ≤ (1/2 : ℝ)^p/32) :
    let Z := correctionMatrix γ (correctionOrder p) (actualBlock γ O F)
    Z.IsHermitian ∧ ‖Z-T‖ ≤ (1/2 : ℝ)^p/16 ∧ ‖Z‖ ≤ 9/16 := by
  have heps : (1/2 : ℝ)^p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hbweak : ‖(γ : ℝ) • compress F O F-T‖ ≤ 1/32 := hbias.trans (by linarith)
  have hw := rawBody_consumer γ hγ O hO F hF T hT hTn hbweak
  try dsimp only at hw ⊢
  have hblock : actualBlock γ O F=response γ (hermitianPart (compress F O F)) := hw.2.1.encoded
  rw [hblock]
  have he := correctionMatrix_error γ hγ (correctionOrder p) _ hw.2.2.1 hw.2.2.2.1
  rw [hw.2.2.2.2.1] at he
  have hsmall := he.trans (correction_tail_budget p)
  have hsym := (hermitianPart_error ((γ : ℝ) • compress F O F) T hT).trans hbias
  rw [hermitianPart_smul] at hsym
  let Z := correctionMatrix γ (correctionOrder p) (response γ (hermitianPart (compress F O F)))
  have hZT : ‖Z-T‖ ≤ (1/2 : ℝ)^p/16 := by
    have hn := norm_add_le (Z-(γ : ℝ) • hermitianPart (compress F O F))
      ((γ : ℝ) • hermitianPart (compress F O F)-T)
    rw [sub_add_sub_cancel] at hn
    linarith
  refine ⟨correctionMatrix_hermitian _ _ _ hw.2.2.1,hZT,?_⟩
  have hn := norm_add_le (Z-T) T
  rw [sub_add_cancel] at hn
  linarith

#print axioms correctionMatrix_error
#print axioms actual_corrected_generator
end Qatlib.FiniteInverseCorrectionCandidate
