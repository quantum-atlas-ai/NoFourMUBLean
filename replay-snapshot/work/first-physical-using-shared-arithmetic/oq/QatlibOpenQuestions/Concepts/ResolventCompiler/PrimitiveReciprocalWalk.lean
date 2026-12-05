import QatlibOpenQuestions.Concepts.ResolventCompiler.ControlledSourceWalk
import QatlibOpenQuestions.Concepts.ResolventCompiler.ExpandedReciprocalWalk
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
OQ source-PR candidate. One actual word connects the original supplied
controlled oracle to the finite reciprocal polynomial of its input block's
Hermitian dilation. Inverse error/extraction and the DS input producer are
separate consumers; this theorem makes no elementary-gate cost claim.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.PrimitiveReciprocalWalkCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate
open ActualHermitianDilationCandidate
open FreshPrefixCandidate RationalPrefixCandidate
open ReciprocalChebyshevDataCandidate ReciprocalTailProducerCandidate
open scoped Classical BigOperators

variable {S H G I : Type} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
  [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
open scoped Classical BigOperators Matrix.Norms.L2Operator

local instance secondPortDecidableEq : DecidableEq (Extended (((Bool × Bool) × S) × H)) := inferInstance

theorem lower_frame_isometry (e : S × (Bool × H) ≃ G) : IsIsometry (loweredFrame e) :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (zeroFrame_isometry _) (coordinateFrame_isometry _)

noncomputable def program (b J k : ℕ) (e : S × (Bool × H) ≃ G) (F : Matrix G I ℂ)
    (body : List (AdjointStep G)) :=
  ExpandedReciprocalWalkCandidate.program J (produce b J) k
    (loweredFrame (LoweredQueryLayoutCandidate.sourceEquiv S H))
    (lower_frame_isometry (LoweredQueryLayoutCandidate.sourceEquiv S H))
    (ControlledSourceWalkCandidate.controlledProgram e F body)

noncomputable def successFrame (J : ℕ) (e : S × (Bool × H) ≃ G) (F : Matrix G I ℂ) :=
  WholeWalkSourceLiftCandidate.transportFrame (L := Labels (J+1)) (m := 2*J+1)
    (loweredFrame (LoweredQueryLayoutCandidate.sourceEquiv S H)) *
      (tagFrame (none : Labels (J+1)) (innerFrame (m := 2*J+1) (I := Extended (S × H)) ()) *
        (loweredFrame e*doubledFrame F))

theorem primitive_consumer (b J : ℕ) (hb : 1 ≤ b) (k : ℕ)
    (e : S × (Bool × H) ≃ G) (F : Matrix G I ℂ) (hF : IsIsometry F)
    (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep G)) (hbody : WellFormedAdjointCircuit body) :
    let cs := program b J k e F body
    let Q := parallelOracle (J := ExpandedReciprocalWalkCandidate.Spectators J)
      (loweredQuery (S := (Bool × Bool) × S) (controlOracle O))
    let R := successFrame J e F
    let A := compress F (evaluate ((layout e).apply (controlOracle O)) body) F
    let T := ∑ j : Fin (J+1), ((coefficient b j.val/mass b J : ℚ) : ℂ) •
      Polynomial.aeval (hermitianDilation A) (Polynomial.Chebyshev.T ℝ ((2*j.val+1 : ℕ) : ℤ))
    WellFormedAdjointCircuit cs ∧ evaluate Q cs ∈ Matrix.unitaryGroup _ ℂ ∧
      IsIsometry R ∧ ‖compress R (evaluate Q cs) R-T‖ ≤ 64*((J+1 : ℕ) : ℝ)/2^k ∧
      adjointQueryCount cs=(2*J+1)*(2*adjointQueryCount body) ∧
      adjointGateCount cs=10*J+5+(2*J+1)*(2*adjointGateCount body+8*adjointQueryCount body+2) ∧
      evaluate Q (adjointCircuit cs)=(evaluate Q cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=(2*J+1)*(2*adjointQueryCount body) ∧
      adjointGateCount (adjointCircuit cs)=10*J+5+(2*J+1)*(2*adjointGateCount body+8*adjointQueryCount body+2) := by
  try dsimp only
  have hc := ControlledPublicSourceWordCandidate.controlled_consumer e O hO body hbody
  try dsimp only at hc
  have hQ₁ : loweredQuery (S := S) (controlOracle O) ∈ Matrix.unitaryGroup _ ℂ := by
    rw [LoweredQueryLayoutCandidate.source_apply]
    exact (layout _).unitary _ (controlOracle_unitary hO)
  have hQ₂ : loweredQuery (S := (Bool × Bool) × S) (controlOracle O) ∈ Matrix.unitaryGroup _ ℂ := by
    rw [LoweredQueryLayoutCandidate.source_apply]
    exact (layout _).unitary _ (controlOracle_unitary hO)
  have hU := hbody.evaluate_unitary ((layout e).unitary _ (controlOracle_unitary hO))
  have hd := actual_dilation _ hQ₁ _ hc.1 _ hc.2.1 _ hU hc.2.2.1 F hF
  try dsimp only at hd
  have hw := ControlledSourceWalkCandidate.controlled_walk e F hF O hO body hbody
  try dsimp only at hw
  have he : evaluate (loweredQuery (S := (Bool × Bool) × S) (controlOracle O))
      (ControlledSourceWalkCandidate.controlledProgram e F body)*
      loweredFrame (LoweredQueryLayoutCandidate.sourceEquiv S H)=
      loweredFrame (LoweredQueryLayoutCandidate.sourceEquiv S H)*controlOracle
        (ChebyshevWalkCandidate.walk
          (evaluate (loweredQuery (S := S) (controlOracle O))
            (ActualHermitianDilationCandidate.program (loweredFrame e)
              (ControlledPublicSourceWordCandidate.program e body))) (loweredFrame e*doubledFrame F)) := hw.2.2.1
  have hx := ExpandedReciprocalWalkCandidate.expanded_consumer b J hb k _ hQ₂ _ hw.1
    _ (lower_frame_isometry (LoweredQueryLayoutCandidate.sourceEquiv S H)) _ hd.2.1.unitary hd.2.2.1
    _ hd.2.1.left_isometry he
  try dsimp only at hx
  rw [hd.2.1.encoded] at hx
  rw [hw.2.2.2.2.1,hw.2.2.2.2.2.1] at hx
  exact hx

#print axioms primitive_consumer
end Qatlib.PrimitiveReciprocalWalkCandidate
