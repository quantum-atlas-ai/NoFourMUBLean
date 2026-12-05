import QatlibOpenQuestions.Concepts.ResolventCompiler.GridLengthSchedule
import Mathlib.Data.Rat.Floor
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
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.Quadrature
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.NonNormalSpec.ResolventWord
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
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
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. Compute D=ceil(1/delta) from the public
rational gap, rather than assuming a near-minimal integer bound. The
grid schedule remains finite and independent of unknown spectral data. -/
set_option autoImplicit false
namespace Qatlib.RationalGapGridCandidate
open GridLengthScheduleCandidate

def reciprocalCeil (δ : ℚ) : ℕ := Nat.ceil δ⁻¹

theorem reciprocalCeil_spec (δ : ℚ) (hδ : 0 < δ) :
    0 < reciprocalCeil δ ∧ 1 ≤ δ*(reciprocalCeil δ : ℚ) ∧
      (reciprocalCeil δ : ℚ) < δ⁻¹+1 := by
  refine ⟨Nat.ceil_pos.mpr (inv_pos.mpr hδ),?_,Nat.ceil_lt_add_one (inv_nonneg.mpr hδ.le)⟩
  have h := (inv_le_iff_one_le_mul₀ hδ).mp (Nat.le_ceil δ⁻¹)
  simpa only [reciprocalCeil,mul_comm] using! h

theorem real_gap_budget (δ : ℚ) (hδ : 0 < δ) : 1 ≤ (δ : ℝ)*(reciprocalCeil δ : ℝ) := by
  exact_mod_cast (reciprocalCeil_spec δ hδ).2.1

theorem node_bound (δ : ℚ) (hδ : 0 < δ) (hδ1 : δ < 1) (p : ℕ) :
    (nodes (reciprocalCeil δ) p : ℝ) < 4*((p+6 : ℕ) : ℝ)/(δ : ℝ) := by
  have hs := reciprocalCeil_spec δ hδ
  have hsmall : (reciprocalCeil δ : ℚ)*δ < 2 := by
    have h := mul_lt_mul_of_pos_right hs.2.2 hδ
    rw [add_mul,inv_mul_cancel₀ hδ.ne',one_mul] at h
    linarith
  have hN : (nodes (reciprocalCeil δ) p : ℚ) < 2*(reciprocalCeil δ : ℚ)*((p+6 : ℕ) : ℚ) := by
    exact_mod_cast count_upper (reciprocalCeil δ) p hs.1
  have hNδ := mul_lt_mul_of_pos_right hN hδ
  have hDδ := mul_lt_mul_of_pos_right hsmall (by positivity : (0 : ℚ) < 2*((p+6 : ℕ) : ℚ))
  have hq : (nodes (reciprocalCeil δ) p : ℚ) < 4*((p+6 : ℕ) : ℚ)/δ := by
    apply (lt_div_iff₀ hδ).2
    nlinarith
  exact_mod_cast hq

theorem schedule (δ : ℚ) (hδ : 0 < δ) (hδ1 : δ < 1) (p : ℕ) :
    1 ≤ (δ : ℝ)*(nodes (reciprocalCeil δ) p : ℝ) ∧
      (1-(δ : ℝ))^nodes (reciprocalCeil δ) p ≤ ((2 : ℝ)^p)⁻¹/48 :=
  GridLengthScheduleCandidate.schedule (δ : ℝ) (by exact_mod_cast hδ) (by exact_mod_cast hδ1)
    (reciprocalCeil δ) p (real_gap_budget δ hδ)

#print axioms reciprocalCeil_spec
#print axioms node_bound
#print axioms schedule
end Qatlib.RationalGapGridCandidate
