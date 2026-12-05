import QatlibOpenQuestions.Concepts.ResolventCompiler.DiskReciprocalScalar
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
/-! OQ source-PR candidate. Assemble the two disk sectors into finite
power, node and indicator-error estimates. Outside nonzeroness remains
part of the hypothesis, including when inverse notation is total. -/
set_option autoImplicit false
namespace Qatlib.SeparatedScalarCertificateCandidate
open DiskReciprocalScalarCandidate

def Separated (δ : ℝ) (inside : Bool) (z : ℂ) : Prop :=
  if inside then ‖z‖ ≤ 1-δ else z≠0 ∧ ‖z⁻¹‖ ≤ 1-δ

theorem scalar_certificate (z : ℂ) (inside : Bool) (δ q : ℝ) (n : ℕ)
    (hδ : 0 < δ) (hq : q < 1) (hp : (1-δ)^n ≤ q) (hs : Separated δ inside z) :
    1-z^n≠0 ∧
      (∀ m : ℕ, m ≤ n → ‖z^m*(1-z^n)⁻¹‖ ≤ (1-q)⁻¹) ∧
      ‖(1-z^n)⁻¹-(if inside then 1 else 0 : ℂ)‖ ≤ q/(1-q) ∧
      ∀ ζ : ℂ, ‖ζ‖=1 → 1-ζ*z≠0 ∧ ‖(1-ζ*z)⁻¹‖ ≤ δ⁻¹ := by
  cases inside
  · change z≠0 ∧ ‖z⁻¹‖ ≤ 1-δ at hs
    have hpow : ‖(z⁻¹)^n‖ ≤ q := (power_norm_bound (z⁻¹) (1-δ) hs.2 n).trans hp
    have hne : 1-z^n≠0 := by
      intro he
      have hh : z^n=1 := (sub_eq_zero.mp he).symm
      have hh' : (z⁻¹)^n=1 := by rw [inv_pow,hh,inv_one]
      rw [hh',norm_one] at hpow
      linarith
    refine ⟨hne,fun m hm => outside_moment z hs.1 n m hm q (by linarith [hs.2]) hq hpow,?_,
      fun ζ hζ => outside_node z ζ δ hδ hs.1 hs.2 hζ⟩
    simpa using! outside_error z hs.1 n q hq hpow
  · change ‖z‖ ≤ 1-δ at hs
    have hpow : ‖z^n‖ ≤ q := (power_norm_bound z (1-δ) hs n).trans hp
    refine ⟨(inverse_bound (z^n) q hq hpow).1,
      fun m _ => inside_moment z n m q (by linarith) hq hpow,?_,
      fun ζ hζ => inside_node z ζ δ hδ hs hζ⟩
    simpa using! inside_error (z^n) q hq hpow

theorem coarse_constants (q ε : ℝ) (hq0 : 0 ≤ q) (hε : ε ≤ 1) (hq : q ≤ ε/48) :
    q < 1 ∧ 6*(1-q)⁻¹ ≤ 12 ∧ 6*(q/(1-q)) ≤ ε/4 := by
  have hq1 : q ≤ 1/48 := by linarith
  have hd : 0 < 1-q := by linarith
  have hprod : ε*q ≤ q := by nlinarith
  refine ⟨by linarith,?_,?_⟩
  · rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hd).2
    linarith
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    nlinarith

#print axioms scalar_certificate
#print axioms coarse_constants
end Qatlib.SeparatedScalarCertificateCandidate
