import QatlibOpenQuestions.Concepts.ResolventCompiler.PreparedRecordRelabel
import QatlibOpenQuestions.Concepts.ResolventCompiler.SampledWindowInstrument
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ChoiKraus.ChoiKrausChar
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.InstrumentCore.PovmBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LinearLearning.ConcisePipeline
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
open Qatlib.Concepts.ShadowModels.ShadowChannel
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

/-! OQ local candidate. The actual words, both sources, source ket and
binary event are relabeled together for the pinned Fin-indexed instrument.
The original execution record law and quantum conditional branch are
identified with that instrument; reindexing changes no word counters. -/
set_option autoImplicit false
namespace Qatlib.SampledReindexedInstrumentCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate Qatlib.Concepts.TensorRegisters.RegisterModel
open scoped ENNReal

variable {H : Type} [Fintype H] [DecidableEq H] {D : ℕ}

noncomputable def joint (e : H ≃ Fin D) (s : ℕ) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (words : Fin (2^s) → List (PreparedStep H)) (hw : ∀ k, PreparedCircuitValid (words k)) (S : Finset H) :
    Instrument (Reg s × Bool) D D :=
  SampledPreparedInstrumentCandidate.instrument s (relabelGate e U) (relabelGate e B)
    ((relabelWiring e).unitary U hU) ((relabelWiring e).unitary B hB)
    (fun k => PreparedWordWiringCandidate.word (relabelWiring e) (words k))
    (fun k => PreparedWordWiringCandidate.word_valid (relabelWiring e) (words k) (hw k))
    (Projector (S.map e.toEmbedding)) (projector_isOrthogonalProjector _)

noncomputable def binary (e : H ≃ Fin D) (s : ℕ) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (words : Fin (2^s) → List (PreparedStep H)) (hw : ∀ k, PreparedCircuitValid (words k)) (S : Finset H) :
    Instrument Bool D D := Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument.forgetRecord (joint e s U B hU hB words hw S)

theorem pure_branch (e : H ≃ Fin D) (s : ℕ) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (words : Fin (2^s) → List (PreparedStep H)) (hw : ∀ k, PreparedCircuitValid (words k))
    (S : Finset H) (j : H) (ω : Reg s) (b : Bool) :
    (joint e s U B hU hB words hw S).branch (ω,b) (outerProduct (Ket (e j)))=
      (((SampledPreparedInstrumentCandidate.recordDist s).prob ω : ℝ) : ℂ) •
        relabelGate e (outerProduct (ProjectiveBranch (Projector S) b
          (ApplyGate (evaluatePrepared U B (words (bitVecEquiv s ω))) (Ket j)))) := by
  erw [joint,SampledPreparedInstrumentCandidate.pure_branch,PreparedRecordRelabelCandidate.word_state,
    relabel_projective_branch,← relabel_outerProduct]

theorem record_probability (e : H ≃ Fin D) (s : ℕ) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (words : Fin (2^s) → List (PreparedStep H)) (hw : ∀ k, PreparedCircuitValid (words k))
    (S : Finset H) (j : H) (ω : Reg s) (b : Bool) :
    instrumentProb (joint e s U B hU hB words hw S) (outerProduct (Ket (e j))) (ω,b)=
      (SampledPreparedInstrumentCandidate.recordDist s).prob ω*
        ProjectiveBranchMass (Projector S) b (ApplyGate (evaluatePrepared U B (words (bitVecEquiv s ω))) (Ket j)) := by
  erw [joint,SampledPreparedInstrumentCandidate.record_probability,PreparedRecordRelabelCandidate.binary_mass]

theorem actual_records_agree (e : H ≃ Fin D) (s : ℕ) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (words : Fin (2^s) → List (PreparedStep H)) (hw : ∀ k, PreparedCircuitValid (words k))
    (S : Finset H) (j : H) (ω : Reg s) (b : Bool) (n : ℕ) :
    SampledBinaryRecordsCandidate.run s U B hU hB words hw (Projector S) (projector_isOrthogonalProjector S) j (ω,b,n)=
      if n=s then ENNReal.ofReal (instrumentProb (joint e s U B hU hB words hw S) (outerProduct (Ket (e j))) (ω,b)) else 0 := by
  rw [SampledBinaryRecordsCandidate.record_law,record_probability]
  by_cases hn : n=s
  · rw [if_pos hn,if_pos hn,ENNReal.ofReal_mul ((SampledPreparedInstrumentCandidate.recordDist s).nonneg ω),
      SampledPreparedInstrumentCandidate.record_weight]
  · rw [if_neg hn,if_neg hn]

theorem probability (e : H ≃ Fin D) (s : ℕ) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (words : Fin (2^s) → List (PreparedStep H)) (hw : ∀ k, PreparedCircuitValid (words k))
    (S : Finset H) (j : H) (b : Bool) :
    instrumentProb (binary e s U B hU hB words hw S) (outerProduct (Ket (e j))) b=
      (∑ k : Fin (2^s), ProjectiveBranchMass (Projector S) b
        (ApplyGate (evaluatePrepared U B (words k)) (Ket j)))/(2 : ℝ)^s := by
  rw [binary,Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument.probability]
  simp_rw [record_probability]
  change (∑ ω : Reg s, ((2 : ℝ)^s)⁻¹ * ProjectiveBranchMass (Projector S) b
    (ApplyGate (evaluatePrepared U B (words (bitVecEquiv s ω))) (Ket j)))=_
  rw [← Finset.mul_sum]
  rw [Equiv.sum_comp (bitVecEquiv s) (fun k => ProjectiveBranchMass (Projector S) b
    (ApplyGate (evaluatePrepared U B (words k)) (Ket j)))]
  ring

theorem conditional (e : H ≃ Fin D) (s : ℕ) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (words : Fin (2^s) → List (PreparedStep H)) (hw : ∀ k, PreparedCircuitValid (words k))
    (S : Finset H) (j : H) (ω : Reg s) (b : Bool)
    (hp : 0 < instrumentProb (joint e s U B hU hB words hw S) (outerProduct (Ket (e j))) (ω,b)) :
    ∃ φ : QState H, ProjectiveConditionalState (Projector S) b
        (ApplyGate (evaluatePrepared U B (words (bitVecEquiv s ω))) (Ket j))=some φ ∧
      (joint e s U B hU hB words hw S).conditionalState (outerProduct (Ket (e j))) (ω,b) hp=
        relabelGate e (outerProduct φ) := by
  let v := ProjectiveBranch (Projector S) b (ApplyGate (evaluatePrepared U B (words (bitVecEquiv s ω))) (Ket j))
  let w := (SampledPreparedInstrumentCandidate.recordDist s).prob ω
  have hwpos : 0 < w := by dsimp only [w,SampledPreparedInstrumentCandidate.recordDist]; positivity
  have hm : 0 < MeasureProb v Finset.univ := by
    rw [record_probability] at hp
    exact (mul_pos_iff_of_pos_left hwpos).mp hp
  refine ⟨PostMeasure v Finset.univ,if_pos hm,?_⟩
  rw [Instrument.conditionalState,record_probability,pure_branch,
    Qatlib.Concepts.InstrumentCore.PovmBridge.outerProduct_postMeasure_univ v hm]
  have hsmul (z : ℂ) (M : Matrix H H ℂ) : relabelGate e (z • M)=z • relabelGate e M := rfl
  rw [Complex.ofReal_mul,hsmul]
  have hwne : (w : ℂ) ≠ 0 := by exact_mod_cast hwpos.ne'
  change (((w : ℂ)*(MeasureProb v Finset.univ : ℂ))⁻¹) • ((w : ℂ) • relabelGate e (outerProduct v))=
    ((MeasureProb v Finset.univ : ℂ)⁻¹) • relabelGate e (outerProduct v)
  rw [smul_smul]
  congr 1
  field_simp

#print axioms pure_branch
#print axioms record_probability
#print axioms actual_records_agree
#print axioms probability
#print axioms conditional
end Qatlib.SampledReindexedInstrumentCandidate
