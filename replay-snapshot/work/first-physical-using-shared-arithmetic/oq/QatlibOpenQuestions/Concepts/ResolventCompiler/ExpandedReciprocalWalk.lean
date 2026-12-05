import QatlibOpenQuestions.Concepts.ResolventCompiler.WholeWalkSourceLift
import QatlibOpenQuestions.Concepts.ResolventCompiler.ReciprocalWalkWord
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
OQ source-PR candidate. The finite reciprocal LCU expands every walk-source
query into the same actual controlled-walk body, through one global public
initialized frame. All original body queries and literal inverse calls pay.
-/
set_option autoImplicit false
namespace Qatlib.ExpandedReciprocalWalkCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open FreshPrefixCandidate RationalPrefixCandidate ChebyshevWalkCandidate
open ReciprocalChebyshevDataCandidate ReciprocalTailProducerCandidate
open WholeWalkSourceLiftCandidate
open scoped Classical BigOperators
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev Spectators (J : ℕ) := Labels (J+1) × (Fin (2*J+1) → Unit)

variable {X H I : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]

noncomputable def program (J : ℕ) (packet : Packet) (k : ℕ)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L) (body : List (AdjointStep X)) :=
  InitializedWordCompilerCandidate.program
    (transportFrame (L := Labels (J+1)) (m := 2*J+1) L) (transportFrame_isometry L hL)
    ((parallelWiring (Spectators J)).word body) (ReciprocalWalkWordCandidate.program (H := H) J packet k)

theorem expanded_consumer (b J : ℕ) (hb : 1 ≤ b) (k : ℕ)
    (Q : Matrix X X ℂ) (hQ : Q ∈ Matrix.unitaryGroup X ℂ)
    (body : List (AdjointStep X)) (hbody : WellFormedAdjointCircuit body)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (V : Matrix H H ℂ) (hV : V ∈ Matrix.unitaryGroup H ℂ) (hVa : Vᴴ=V)
    (F : Matrix H I ℂ) (hF : IsIsometry F)
    (he : evaluate Q body*L=L*controlOracle (walk V F)) :
    let cs := program J (produce b J) k L hL body
    let O := parallelOracle (J := Spectators J) Q
    let R := transportFrame (L := Labels (J+1)) (m := 2*J+1) L *
      (tagFrame (none : Labels (J+1)) (innerFrame (m := 2*J+1) (I := H) ()) * F)
    let T := ∑ j : Fin (J+1), ((coefficient b j.val/mass b J : ℚ) : ℂ) •
      Polynomial.aeval (compress F V F) (Polynomial.Chebyshev.T ℝ ((2*j.val+1 : ℕ) : ℤ))
    WellFormedAdjointCircuit cs ∧ evaluate O cs ∈ Matrix.unitaryGroup _ ℂ ∧
      IsIsometry R ∧ ‖compress R (evaluate O cs) R-T‖ ≤ 64*((J+1 : ℕ) : ℝ)/2^k ∧
      adjointQueryCount cs=(2*J+1)*adjointQueryCount body ∧
      adjointGateCount cs=10*J+5+(2*J+1)*adjointGateCount body ∧
      evaluate O (adjointCircuit cs)=(evaluate O cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=(2*J+1)*adjointQueryCount body ∧
      adjointGateCount (adjointCircuit cs)=10*J+5+(2*J+1)*adjointGateCount body := by
  try dsimp only
  let a : Fin (2*J+1) := ⟨0,by omega⟩
  let R₀ := tagFrame (none : Labels (J+1)) (innerFrame (m := 2*J+1) (I := H) ()) * F
  let E := transportFrame (L := Labels (J+1)) (m := 2*J+1) L
  let outer := ReciprocalWalkWordCandidate.program (H := H) J (produce b J) k
  let src := sourceOracle (L := Labels (J+1)) a (parallelOracle (J := Unit) (walk V F))
  let w := parallelWiring (H := X) (Spectators J)
  have houter := ReciprocalWalkWordCandidate.reciprocal_walk_consumer b J hb k V hV hVa F hF
  try dsimp only at houter
  have hE : IsIsometry E := transportFrame_isometry L hL
  have hW : walk V F ∈ Matrix.unitaryGroup H ℂ :=
    (Matrix.unitaryGroup H ℂ).mul_mem (reflectionAbout_unitary (rangeProjector_isOrthogonalProjector hF)) hV
  have hsrc : src ∈ Matrix.unitaryGroup _ ℂ := sourceOracle_unitary a (parallelOracle_unitary hW)
  have hlift : evaluate (w.apply Q) (w.word body)*E=E*src := by
    rw [w.word_evaluate]
    exact lifted_transport a L (evaluate Q body) (walk V F) he
  have hfull := InitializedWordCompilerCandidate.initialized_substitution (w.apply Q) (w.unitary Q hQ)
    (w.word body) (w.word_wellFormed body hbody) E hE src hsrc hlift outer houter.1
  try dsimp only at hfull
  have hq := hfull.2.2.2.1
  have hg := hfull.2.2.2.2.1
  have hcounts := w.word_counts body
  have hoq : adjointQueryCount outer=2*J+1 := houter.2.2.2.2.1
  have hog : adjointGateCount outer=10*J+5 := houter.2.2.2.2.2.1
  rw [hoq,hcounts.1] at hq
  rw [hoq,hog,hcounts.2] at hg
  have herr := houter.2.2.2.1
  have hc := GuardedSourceCompilerCandidate.compress_intertwining E hE R₀ _ _ hfull.2.1
  refine ⟨hfull.1,hfull.1.evaluate_unitary (w.unitary Q hQ),Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hE houter.2.2.1,
    ?_,hq,hg,evaluate_adjointCircuit _ _,?_,?_⟩
  · change ‖compress (E*R₀)
      (evaluate (w.apply Q) (InitializedWordCompilerCandidate.program E hE (w.word body) outer))
      (E*R₀)-_‖ ≤ _
    rw [hc]
    exact herr
  · simpa only [adjointQueryCount_adjointCircuit] using! hq
  · simpa only [adjointGateCount_adjointCircuit] using! hg

#print axioms expanded_consumer
end Qatlib.ExpandedReciprocalWalkCandidate
