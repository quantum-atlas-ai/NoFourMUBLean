import QatlibOpenQuestions.Concepts.ResolventCompiler.InitializedWordCompiler
import QatlibOpenQuestions.Concepts.ResolventCompiler.GuardedSourceCompiler
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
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
/-! OQ source-PR candidate. A public known-gate list and its literal
adjoint sandwich an actual source word. Every known list entry is paid;
the complete Fourier matrix is not charged as an unexplained single gate.
Efficient realization of the public frame extensions remains separate. -/
set_option autoImplicit false
namespace Qatlib.FramedKnownConjugationCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

noncomputable def knownWord (F : Matrix H I ℂ) (gs : List (Matrix I I ℂ)) : List (AdjointStep H) :=
  gs.map (fun G => .gate (frameUnitary F G))

theorem known_evaluate (O : Matrix H H ℂ) (F : Matrix H I ℂ) (hF : IsIsometry F)
    (gs : List (Matrix I I ℂ)) : evaluate O (knownWord F gs)=frameUnitary F gs.prod := by
  induction gs with
  | nil => simp [knownWord,evaluate]
  | cons G gs ih =>
    simp only [knownWord,List.map_cons,evaluate,instructionMatrix,List.prod_cons] at ih ⊢
    rw [ih,frameUnitary_mul F hF]

theorem known_wellFormed (F : Matrix H I ℂ) (hF : IsIsometry F) (gs : List (Matrix I I ℂ))
    (hgs : ∀ G ∈ gs, G ∈ Matrix.unitaryGroup I ℂ) : WellFormedAdjointCircuit (knownWord F gs) := by
  induction gs with
  | nil => simp [knownWord]
  | cons G gs ih =>
    exact (WellFormedAdjointCircuit.gate_cons_iff _ _).mpr
      ⟨frameUnitary_unitary F hF G (hgs G (by simp)),ih (fun V hV => hgs V (by simp [hV]))⟩

omit [Fintype H] [DecidableEq I] in
theorem known_counts (F : Matrix H I ℂ) (gs : List (Matrix I I ℂ)) :
    adjointQueryCount (knownWord F gs)=0 ∧ adjointGateCount (knownWord F gs)=gs.length := by
  induction gs with
  | nil => simp [knownWord,adjointQueryCount,adjointGateCount]
  | cons G gs ih =>
    simp only [knownWord,List.map_cons,adjointQueryCount,adjointGateCount,List.length_cons] at ih ⊢
    omega

noncomputable def program (F : Matrix H I ℂ) (gs : List (Matrix I I ℂ)) (body : List (AdjointStep H)) :=
  knownWord F gs ++ body ++ adjointCircuit (knownWord F gs)

theorem frameUnitary_left (F : Matrix H I ℂ) (hF : IsIsometry F) (G : Matrix I I ℂ) :
    Fᴴ*frameUnitary F G=G*Fᴴ := by
  have h := congrArg Matrix.conjTranspose (frameUnitary_frame F hF Gᴴ)
  simpa only [Matrix.conjTranspose_mul,frameUnitary_adjoint,Matrix.conjTranspose_conjTranspose] using h

theorem conjugate_corner (F : Matrix H I ℂ) (hF : IsIsometry F)
    (G : Matrix I I ℂ) (U : Matrix H H ℂ) :
    compress F (frameUnitary F G*U*(frameUnitary F G)ᴴ) F=G*compress F U F*Gᴴ := by
  rw [frameUnitary_adjoint]
  simp only [compress,← Matrix.mul_assoc]
  rw [frameUnitary_left F hF]
  simp only [Matrix.mul_assoc,frameUnitary_frame F hF]

theorem actual_conjugation (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body)
    (F : Matrix H I ℂ) (hF : IsIsometry F) (gs : List (Matrix I I ℂ))
    (hgs : ∀ G ∈ gs, G ∈ Matrix.unitaryGroup I ℂ) :
    let cs := program F gs body
    WellFormedAdjointCircuit cs ∧
      ProjectedUnitaryEncoding (gs.prod*compress F (evaluate O body) F*(gs.prod)ᴴ) (evaluate O cs) F F ∧
      adjointQueryCount cs=adjointQueryCount body ∧
      adjointGateCount cs=adjointGateCount body+2*gs.length ∧
      evaluate O (adjointCircuit cs)=(evaluate O cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=adjointQueryCount body ∧
      adjointGateCount (adjointCircuit cs)=adjointGateCount body+2*gs.length := by
  try dsimp only
  have hk := known_wellFormed F hF gs hgs
  have hw := (hk.append hb).append hk.adjointCircuit
  have he : evaluate O (program F gs body)=frameUnitary F gs.prod*evaluate O body*(frameUnitary F gs.prod)ᴴ := by
    rw [program,evaluate_append,evaluate_append,evaluate_adjointCircuit,known_evaluate O F hF]
  have hn := known_counts F gs
  have hq : adjointQueryCount (program F gs body)=adjointQueryCount body := by
    simp [program,hn.1]
  have hg : adjointGateCount (program F gs body)=adjointGateCount body+2*gs.length := by
    simp only [program,adjointGateCount_append,adjointGateCount_adjointCircuit,hn.2]
    omega
  refine ⟨hw,⟨hw.evaluate_unitary hO,hF,hF,?_⟩,hq,hg,evaluate_adjointCircuit _ _,?_,?_⟩
  · rw [he,conjugate_corner F hF]
  · simpa only [adjointQueryCount_adjointCircuit] using hq
  · simpa only [adjointGateCount_adjointCircuit] using hg

#print axioms actual_conjugation
end Qatlib.FramedKnownConjugationCandidate
