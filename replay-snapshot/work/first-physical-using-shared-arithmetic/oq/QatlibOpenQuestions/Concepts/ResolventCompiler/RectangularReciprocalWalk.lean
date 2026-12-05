import QatlibOpenQuestions.Concepts.ResolventCompiler.RectangularSourceWalk
import QatlibOpenQuestions.Concepts.ResolventCompiler.PrimitiveReciprocalWalk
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

/-! OQ source-PR candidate. The same finite rational coefficients and
expanded PREP/SELECT word act on a rectangular corner of the original
controlled source. All repetitions, complete controls and literal
adjoints retain their actual query and known-macro counts. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.RectangularReciprocalWalkCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate
open FreshPrefixCandidate RationalPrefixCandidate
open ReciprocalChebyshevDataCandidate ReciprocalTailProducerCandidate
open scoped Classical BigOperators

variable {S H G I O : Type} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
  [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
open scoped Classical BigOperators Matrix.Norms.L2Operator

local instance secondPortDecidableEq : DecidableEq (Extended (((Bool × Bool) × S) × H)) := inferInstance

noncomputable def program (b J k : ℕ) (e : S × (Bool × H) ≃ G)
    (F : Matrix G O ℂ) (R : Matrix G I ℂ) (body : List (AdjointStep G)) :=
  ExpandedReciprocalWalkCandidate.program J (produce b J) k
    (loweredFrame (LoweredQueryLayoutCandidate.sourceEquiv S H))
    (PrimitiveReciprocalWalkCandidate.lower_frame_isometry (LoweredQueryLayoutCandidate.sourceEquiv S H))
    (RectangularSourceWalkCandidate.controlledProgram e F R body)

noncomputable def successFrame (J : ℕ) (e : S × (Bool × H) ≃ G)
    (F : Matrix G O ℂ) (R : Matrix G I ℂ) :=
  WholeWalkSourceLiftCandidate.transportFrame (L := Labels (J+1)) (m := 2*J+1)
    (loweredFrame (LoweredQueryLayoutCandidate.sourceEquiv S H)) *
      (tagFrame (none : Labels (J+1)) (innerFrame (m := 2*J+1) (I := Extended (S × H)) ()) *
        (loweredFrame e*RectangularHermitianDilationCandidate.frame F R))

theorem primitive_consumer (b J : ℕ) (hb : 1 ≤ b) (k : ℕ)
    (e : S × (Bool × H) ≃ G) (F : Matrix G O ℂ) (R : Matrix G I ℂ)
    (hF : IsIsometry F) (hR : IsIsometry R)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep G)) (hbody : WellFormedAdjointCircuit body) :
    let cs := program b J k e F R body
    let Q := parallelOracle (J := ExpandedReciprocalWalkCandidate.Spectators J)
      (loweredQuery (S := (Bool × Bool) × S) (controlOracle U))
    let V := successFrame J e F R
    let A := compress F (evaluate ((layout e).apply (controlOracle U)) body) R
    let T := ∑ j : Fin (J+1), ((coefficient b j.val/mass b J : ℚ) : ℂ) •
      Polynomial.aeval (hermitianDilation A) (Polynomial.Chebyshev.T ℝ ((2*j.val+1 : ℕ) : ℤ))
    WellFormedAdjointCircuit cs ∧ evaluate Q cs ∈ Matrix.unitaryGroup _ ℂ ∧
      IsIsometry V ∧ ‖compress V (evaluate Q cs) V-T‖ ≤ 64*((J+1 : ℕ) : ℝ)/2^k ∧
      adjointQueryCount cs=(2*J+1)*(2*adjointQueryCount body) ∧
      adjointGateCount cs=10*J+5+(2*J+1)*(2*adjointGateCount body+8*adjointQueryCount body+2) ∧
      evaluate Q (adjointCircuit cs)=(evaluate Q cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=(2*J+1)*(2*adjointQueryCount body) ∧
      adjointGateCount (adjointCircuit cs)=10*J+5+(2*J+1)*(2*adjointGateCount body+8*adjointQueryCount body+2) := by
  try dsimp only
  have hc := ControlledPublicSourceWordCandidate.controlled_consumer e U hU body hbody
  try dsimp only at hc
  have hQ₁ : loweredQuery (S := S) (controlOracle U) ∈ Matrix.unitaryGroup _ ℂ := by
    rw [LoweredQueryLayoutCandidate.source_apply]
    exact (layout _).unitary _ (controlOracle_unitary hU)
  have hQ₂ : loweredQuery (S := (Bool × Bool) × S) (controlOracle U) ∈ Matrix.unitaryGroup _ ℂ := by
    rw [LoweredQueryLayoutCandidate.source_apply]
    exact (layout _).unitary _ (controlOracle_unitary hU)
  have hV := hbody.evaluate_unitary ((layout e).unitary _ (controlOracle_unitary hU))
  have hd := RectangularHermitianDilationCandidate.actual_dilation _ hQ₁ _ hc.1 _ hc.2.1
    _ hV hc.2.2.1 F R hF hR
  try dsimp only at hd
  have hw := RectangularSourceWalkCandidate.controlled_walk e F R hF hR U hU body hbody
  try dsimp only at hw
  have he : evaluate (loweredQuery (S := (Bool × Bool) × S) (controlOracle U))
      (RectangularSourceWalkCandidate.controlledProgram e F R body)*
      loweredFrame (LoweredQueryLayoutCandidate.sourceEquiv S H)=
      loweredFrame (LoweredQueryLayoutCandidate.sourceEquiv S H)*controlOracle
        (ChebyshevWalkCandidate.walk
          (evaluate (loweredQuery (S := S) (controlOracle U))
            (ActualHermitianDilationCandidate.program (loweredFrame e)
              (ControlledPublicSourceWordCandidate.program e body)))
          (loweredFrame e*RectangularHermitianDilationCandidate.frame F R)) := hw.2.2.1
  have hx := ExpandedReciprocalWalkCandidate.expanded_consumer b J hb k _ hQ₂ _ hw.1
    _ (PrimitiveReciprocalWalkCandidate.lower_frame_isometry (LoweredQueryLayoutCandidate.sourceEquiv S H))
    _ hd.2.1.unitary hd.2.2.1 _ hd.2.1.left_isometry he
  try dsimp only at hx
  rw [hd.2.1.encoded] at hx
  rw [hw.2.2.2.2.1,hw.2.2.2.2.2.1] at hx
  exact hx

#print axioms primitive_consumer
end Qatlib.RectangularReciprocalWalkCandidate
