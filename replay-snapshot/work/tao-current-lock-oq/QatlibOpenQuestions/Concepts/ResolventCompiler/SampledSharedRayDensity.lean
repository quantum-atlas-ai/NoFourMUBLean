import QatlibOpenQuestions.Concepts.ResolventCompiler.SampledReindexedInstrument
import QatlibOpenQuestions.Concepts.ResolventCompiler.IsometricBinaryDecode
import QatlibOpenQuestions.Concepts.ResolventCompiler.PureBranchDensity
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
open Qatlib.Concepts.SpectralReadout.PhaseReadout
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

/-! OQ local candidate. An arbitrary sampled family whose actual
successful branches share one isometric data ray has one final density.
All positive records are included with their true weights; zero records
are handled by the instrument's positive-semidefinite branch law. -/
set_option autoImplicit false
namespace Qatlib.SampledSharedRayDensityCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open scoped ENNReal ComplexOrder

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I] {D : ℕ}

theorem conditional_density (e : H ≃ Fin D) (s : ℕ) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (words : Fin (2^s) → List (PreparedStep H)) (hw : ∀ k, PreparedCircuitValid (words k))
    (S : Finset H) (j : H) (E : Matrix H I ℂ) (hE : IsIsometry E) (v : QState I)
    (hray : ∀ k, ∃ b : ℂ, ProjectiveBranch (Projector S) true
      (ApplyGate (evaluatePrepared U B (words k)) (Ket j))=b • (E *ᵥ v))
    (hs : 0 < instrumentProb (SampledReindexedInstrumentCandidate.binary e s U B hU hB words hw S)
      (outerProduct (Ket (e j))) true) :
    (SampledReindexedInstrumentCandidate.binary e s U B hU hB words hw S).conditionalState
      (outerProduct (Ket (e j))) true hs=relabelGate e (E*staticLchsOutputDensity v*Eᴴ) := by
  apply Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument.constant_conditional _ _ (outerProduct_posSemidef _) _ ?_ hs
  intro ω hω
  have hm := hω
  rw [SampledReindexedInstrumentCandidate.record_probability] at hm
  have hwpos : 0 < (SampledPreparedInstrumentCandidate.recordDist s).prob ω := by
    dsimp only [SampledPreparedInstrumentCandidate.recordDist]
    positivity
  have hp := (mul_pos_iff_of_pos_left hwpos).mp hm
  obtain ⟨φ,hφ,hden⟩ := SampledReindexedInstrumentCandidate.conditional e s U B hU hB words hw S j ω true hω
  obtain ⟨b,hb⟩ := hray (bitVecEquiv s ω)
  obtain ⟨χ,hχ,_,hχden⟩ := IsometricBinaryDecodeCandidate.conditional_density _ _ E hE v b hb hp
  have he : φ=E *ᵥ χ := Option.some.inj (hφ.symm.trans hχ)
  erw [hden]
  rw [he,PureBranchDensityCandidate.outer_image,hχden]

#print axioms conditional_density
end Qatlib.SampledSharedRayDensityCandidate
