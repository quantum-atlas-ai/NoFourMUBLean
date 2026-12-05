import QatlibOpenQuestions.Concepts.ResolventCompiler.SampledPublicAmplification
import QatlibOpenQuestions.Concepts.ResolventCompiler.PublicAmplificationPositiveBranch
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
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
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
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

/-! OQ local candidate. The real sampled instrument preserves its
decoded density on positive total success even when no amplitude floor
is available. All positive records are included with their actual
weights; a lower bound on overall success remains a separate theorem. -/
set_option autoImplicit false
namespace Qatlib.SampledPositiveBranchDensityCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral SampledPublicAmplificationCandidate
open scoped ComplexOrder

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I] {D : ℕ}

theorem conditional_density_of_positive (e : PublicFramedAmplificationCandidate.Work H ≃ Fin D)
    (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (a : ℚ)
    (hs : 0 < instrumentProb (instrument e F hF U B hU hB body hb j a)
      (outerProduct (Ket (e (Sum.inl (false,j))))) true) :
    (instrument e F hF U B hU hB body hb j a).conditionalState
        (outerProduct (Ket (e (Sum.inl (false,j))))) true hs=
      relabelGate e (PublicFramedAmplificationCandidate.outputFrame F*
        staticLchsOutputDensity (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j)*
        (PublicFramedAmplificationCandidate.outputFrame F)ᴴ) := by
  apply Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument.constant_conditional _ _ (outerProduct_posSemidef _) _ ?_ hs
  intro ω hω
  have hm := hω
  change 0 < instrumentProb (SampledReindexedInstrumentCandidate.joint e _ _ _ _ _ _ _ _) _ (ω,true) at hm
  rw [SampledReindexedInstrumentCandidate.record_probability] at hm
  have hwpos : 0 < (SampledPreparedInstrumentCandidate.recordDist (PublicAmplificationWindowCandidate.bits a)).prob ω := by
    dsimp only [SampledPreparedInstrumentCandidate.recordDist]
    positivity
  have hp := (mul_pos_iff_of_pos_left hwpos).mp hm
  obtain ⟨φ,hφ,hden⟩ := SampledReindexedInstrumentCandidate.conditional e _ _ _
    (source_unitary U hU) (source_unitary B hB) _ (family_valid F hF U B hU hB body hb j a)
    _ (Sum.inl (false,j)) ω true hω
  obtain ⟨χ,hχ,_,hχden⟩ := PublicAmplificationPositiveBranchCandidate.decoded_output_of_positive_branch
    F hF U B hU hB body hb j (bitVecEquiv (PublicAmplificationWindowCandidate.bits a) ω).val hp
  have he : φ=PublicFramedAmplificationCandidate.outputFrame F *ᵥ χ := Option.some.inj (hφ.symm.trans hχ)
  erw [hden]
  rw [he,PureBranchDensityCandidate.outer_image,hχden]

#print axioms conditional_density_of_positive
end Qatlib.SampledPositiveBranchDensityCandidate
