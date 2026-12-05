import QatlibOpenQuestions.Concepts.ResolventCompiler.PreparedWordWiring
import Qatlib.Concepts.TensorRegisters.RegisterModel.RegisterMeasurement
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.InstrumentCore.PovmBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.TensorRegisters.RegisterModel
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

/-! OQ local candidate. Relabel the complete two-oracle word, source
basis state and binary event together. This connects arbitrary finite
work registers to the pinned Fin-indexed instrument API without changing
either oracle count or measuring individual successful data labels. -/
set_option autoImplicit false
namespace Qatlib.PreparedRecordRelabelCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate Qatlib.Concepts.TensorRegisters.RegisterModel

variable {H G : Type} [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]

omit [Fintype H] [Fintype G] in
theorem ket_relabel (e : H ≃ G) (j : H) : Ket (e j)=relabelState e (Ket j) := by
  ext i
  simp [Qatlib.Foundations.PureStateMath.Ket,relabelState,e.symm_apply_eq]

theorem word_state (e : H ≃ G) (U B : Matrix H H ℂ) (body : List (PreparedStep H)) (j : H) :
    ApplyGate (evaluatePrepared (relabelGate e U) (relabelGate e B)
      (PreparedWordWiringCandidate.word (relabelWiring e) body)) (Ket (e j))=
      relabelState e (ApplyGate (evaluatePrepared U B body) (Ket j)) := by
  erw [PreparedWordWiringCandidate.evaluate_word (relabelWiring e) U B body]
  change ApplyGate (relabelGate e (evaluatePrepared U B body)) (Ket (e j))=_
  rw [ket_relabel,applyGate_relabelGate]

theorem binary_mass (e : H ≃ G) (U B : Matrix H H ℂ) (body : List (PreparedStep H))
    (j : H) (S : Finset H) (b : Bool) :
    ProjectiveBranchMass (Projector (S.map e.toEmbedding)) b
      (ApplyGate (evaluatePrepared (relabelGate e U) (relabelGate e B)
        (PreparedWordWiringCandidate.word (relabelWiring e) body)) (Ket (e j)))=
      ProjectiveBranchMass (Projector S) b (ApplyGate (evaluatePrepared U B body) (Ket j)) := by
  rw [word_state,ProjectiveBranchMass,relabel_projective_branch,measureProb_relabel_univ]
  rfl

#print axioms word_state
#print axioms binary_mass
end Qatlib.PreparedRecordRelabelCandidate
