import QatlibOpenQuestions.Concepts.ResolventCompiler.FourierMomentBounds
import QatlibOpenQuestions.Concepts.ResolventCompiler.PowerInverseGridConsumer
import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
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
open Qatlib.Concepts.CoherentSim.FactorialTaylor
open Qatlib.Concepts.CoherentSim.TaylorBounds
open Qatlib.Concepts.CoherentSim.TaylorEncoding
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
/-! OQ source-PR candidate. The actual source word consumes a proved
42n inverse norm derived from finite moment and node bounds. These
spectral bounds remain explicit; no whole inverse norm is assumed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 16384
namespace Qatlib.MomentBoundGridConsumerCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate
open ReciprocalChebyshevDataCandidate DilationReciprocalErrorCandidate FiniteGridInverseCandidate

variable {S Y X H I : Type} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
  [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem dyadic_inverse_bound (s : ℕ) (M B : Matrix I I ℂ)
    (hm : ∀ m : Fin (2^s), ‖M^m.val*B‖ ≤ 12)
    (hR : ∀ j : Fin (2^s), ‖RootResolventMomentsCandidate.inverseBlock (2^s) j M B‖ ≤ 6*(2 : ℝ)^s) :
    ‖DyadicIdealGridCertificateCandidate.inverse s M B‖ ≤ 42*(2 : ℝ)^s := by
  rw [DyadicIdealGridCertificateCandidate.inverse,l2_norm_relabelGate]
  have h := FourierMomentBoundsCandidate.inverse_norm_bound (2^s) (pow_pos (by decide) _) M B
    (6*(2 : ℝ)^s) (by positivity) hm hR
  apply h.trans
  push_cast
  linarith

theorem actual_projector_consumer (s p : ℕ) (e : S × (Bool × Y) ≃ X)
    (O : Matrix Y Y ℂ) (hO : O ∈ Matrix.unitaryGroup Y ℂ)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (he : evaluate ((layout e).apply (controlOracle O)) body*L=L*controlOracle U)
    (F : Matrix H I ℂ) (hF : IsIsometry F) (M : Matrix I I ℂ)
    (hM : compress F U F=(9/25 : ℝ) • M)
    (B P : Matrix I I ℂ) (hB : (1-M^(2^s))*B=1)
    (hm : ∀ m : Fin (2^s), ‖M^m.val*B‖ ≤ 12)
    (hR : ∀ j : Fin (2^s), ‖RootResolventMomentsCandidate.inverseBlock (2^s) j M B‖ ≤ 6*(2 : ℝ)^s)
    (hP : ‖B-P‖ ≤ ((2 : ℝ)^p)⁻¹/4) :
    let J := cutoffJ (kappa s) (p+1)
    let cs := FiniteGridInverseCandidate.program s p p e L hL F body
    let Q := parallelOracle (J := ExpandedReciprocalWalkCandidate.Spectators J)
      (loweredQuery (S := (Bool × Bool) × (Reg s × (Reg s × (Fin 4 × (Reg s × S))))) (controlOracle O))
    let R := PrimitiveReciprocalWalkCandidate.successFrame J (GridSourceLayoutCandidate.sourceEquiv s e)
      (FiniteGridInverseCandidate.inputFrame s L F)
    let S₀ : ℝ := mass (cutoffB (kappa s) (p+1)) J
    let γ := S₀/(4*(2 : ℝ)^s)
    WellFormedAdjointCircuit cs ∧
      BlockEncoding P (evaluate Q cs) (FiniteGridProjectorCandidate.outputFrame s (R*dilationRightᴴ))
        (FiniteGridProjectorCandidate.outputFrame s (R*dilationLeftᴴ)) γ (((2 : ℝ)^p)⁻¹) ∧
      γ ≤ 2688*((p+Nat.clog 2 (kappa s)+9 : ℕ) : ℝ) ∧
      adjointQueryCount cs=(2*J+1)*(2*adjointQueryCount body) ∧
      adjointGateCount cs=10*J+5+(2*J+1)*
        (2*(adjointGateCount body+5+2*FramedNumericalFourierCandidate.gateBound s+3*s)+8*adjointQueryCount body+2) ∧
      evaluate Q (adjointCircuit cs)=(evaluate Q cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=(2*J+1)*(2*adjointQueryCount body) ∧
      adjointGateCount (adjointCircuit cs)=10*J+5+(2*J+1)*
        (2*(adjointGateCount body+5+2*FramedNumericalFourierCandidate.gateBound s+3*s)+8*adjointQueryCount body+2) :=
  PowerInverseGridConsumerCandidate.actual_projector_consumer s p e O hO body hb L hL U hU he F hF M hM
    B P hB (dyadic_inverse_bound s M B hm hR) hP

#print axioms dyadic_inverse_bound
#print axioms actual_projector_consumer
end Qatlib.MomentBoundGridConsumerCandidate
