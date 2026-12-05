import QatlibOpenQuestions.Concepts.ResolventCompiler.GridPreconditionerPerturbation
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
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
open Qatlib.Concepts.GateVocabulary.GateVocab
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
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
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
/-! OQ source-PR candidate. A finite public integer phase precision
meets the earlier inverse-stability budget epsilon/(2^14 n), for
epsilon=2^-p and n=2^s. No spectral inverse certificate is assumed here. -/
set_option autoImplicit false
namespace Qatlib.GridPhasePrecisionCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open scoped Matrix.Norms.L2Operator

def phaseBits (s p : ℕ) : ℕ :=
  p+14+s+Nat.clog 2 (3*s+8*FramedNumericalFourierCandidate.gateBound s+1)

theorem native_budget (s p : ℕ) :
    ((25 : ℝ)*s+68*FramedNumericalFourierCandidate.gateBound s)/(9*(2 : ℝ)^phaseBits s p) ≤
      ((2 : ℝ)^p)⁻¹/((2 : ℝ)^14*(2 : ℝ)^s) := by
  let t := Nat.clog 2 (3*s+8*FramedNumericalFourierCandidate.gateBound s+1)
  have ht : (3 : ℝ)*s+8*FramedNumericalFourierCandidate.gateBound s+1 ≤ (2 : ℝ)^t := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2)
      (3*s+8*FramedNumericalFourierCandidate.gateBound s+1)
  have hn : ((25 : ℝ)*s+68*FramedNumericalFourierCandidate.gateBound s)/9 ≤ (2 : ℝ)^t := by
    nlinarith [Nat.cast_nonneg (α := ℝ) s,
      Nat.cast_nonneg (α := ℝ) (FramedNumericalFourierCandidate.gateBound s)]
  calc
    _ = (((25 : ℝ)*s+68*FramedNumericalFourierCandidate.gateBound s)/9)/(2 : ℝ)^phaseBits s p := by ring
    _ ≤ (2 : ℝ)^t/(2 : ℝ)^phaseBits s p := div_le_div_of_nonneg_right hn (by positivity)
    _ = _ := by
      change (2 : ℝ)^t/2^(p+14+s+t)=(2^p)⁻¹/(2^14*2^s)
      simp only [pow_add]
      field_simp

theorem native_preconditioner_budget {I : Type} [Fintype I] [DecidableEq I]
    (s p : ℕ) (M : Matrix I I ℂ) (hM : ‖M‖ ≤ 25/9) :
    let b := phaseBits s p
    let T := DyadicHadamardFactorCandidate.factor s (DyadicPreconditionerWordCandidate.gridZero (I := I) s)
    let W := FramedNumericalFourierCandidate.matrix (I := I) s b
    let W₀ := GridPreconditionerPerturbationCandidate.idealFourier (I := I) s
    ‖T*(W*(1-Matrix.kroneckerMap (· * ·) (DyadicGridPhaseCandidate.matrix s b) M)*Wᴴ)*T-
      T*(W₀*(1-Matrix.kroneckerMap (· * ·) (DyadicGridPhaseCandidate.ideal s) M)*W₀ᴴ)*T‖ ≤
      ((2 : ℝ)^p)⁻¹/((2 : ℝ)^14*(2 : ℝ)^s) :=
  (GridPreconditionerPerturbationCandidate.native_error s (phaseBits s p) M hM).trans (native_budget s p)

#print axioms native_budget
#print axioms native_preconditioner_budget
end Qatlib.GridPhasePrecisionCandidate
