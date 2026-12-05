import QatlibOpenQuestions.Concepts.ResolventCompiler.PublicFramedAmplification
import QatlibOpenQuestions.Concepts.ResolventCompiler.SampledReindexedInstrument
import QatlibOpenQuestions.Concepts.ResolventCompiler.PureBranchDensity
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

/-! OQ local candidate. Execute a public finite fair-bit window of the
actual attenuated framed AA words and only one binary measurement. The
joint and record-forgotten instruments retain the quantum output. Every
actual record spends exactly the public bit budget, success is at least
one quarter, and successful data density is preserved after weighting. -/
set_option autoImplicit false
namespace Qatlib.SampledPublicAmplificationCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral TwoFrameBridgeCandidate
open scoped ENNReal ComplexOrder

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I] {D : ℕ}

noncomputable def family (F : Matrix H I ℂ) (body : List (PreparedStep H)) (j : H) (a : ℚ)
    (k : Fin (2^PublicAmplificationWindowCandidate.bits a)) :=
  PublicFramedAmplificationCandidate.program F body j k.val

theorem source_unitary (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) :
    PublicFramedAmplificationCandidate.query U ∈ Matrix.unitaryGroup (PublicFramedAmplificationCandidate.Work H) ℂ :=
  doubledWiring.unitary _ (parallelOracle_unitary hU)

theorem family_valid (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (a : ℚ)
    (k : Fin (2^PublicAmplificationWindowCandidate.bits a)) : PreparedCircuitValid (family F body j a k) :=
  (PublicFramedAmplificationCandidate.consumer F hF U B hU hB body hb j k.val).1

noncomputable def joint (e : PublicFramedAmplificationCandidate.Work H ≃ Fin D)
    (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (a : ℚ) :=
  SampledReindexedInstrumentCandidate.joint e (PublicAmplificationWindowCandidate.bits a)
    (PublicFramedAmplificationCandidate.query U) (PublicFramedAmplificationCandidate.query B)
    (source_unitary U hU) (source_unitary B hB) (family F body j a) (family_valid F hF U B hU hB body hb j a)
    (PublicFramedAmplificationCandidate.successSet H)

noncomputable def instrument (e : PublicFramedAmplificationCandidate.Work H ≃ Fin D)
    (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (a : ℚ) :=
  Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument.forgetRecord (joint e F hF U B hU hB body hb j a)

noncomputable def execution (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (a : ℚ) :=
  SampledBinaryRecordsCandidate.run (PublicAmplificationWindowCandidate.bits a)
    (PublicFramedAmplificationCandidate.query U) (PublicFramedAmplificationCandidate.query B)
    (source_unitary U hU) (source_unitary B hB) (family F body j a) (family_valid F hF U B hU hB body hb j a)
    (Projector (PublicFramedAmplificationCandidate.successSet H)) (projector_isOrthogonalProjector _)
    (Sum.inl (false,j))

theorem actual_records (e : PublicFramedAmplificationCandidate.Work H ≃ Fin D)
    (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (a : ℚ)
    (ω : Reg (PublicAmplificationWindowCandidate.bits a)) (b : Bool) (n : ℕ) :
    execution F hF U B hU hB body hb j a (ω,b,n)=
      if n=PublicAmplificationWindowCandidate.bits a then ENNReal.ofReal
        (instrumentProb (joint e F hF U B hU hB body hb j a) (outerProduct (Ket (e (Sum.inl (false,j))))) (ω,b)) else 0 :=
  SampledReindexedInstrumentCandidate.actual_records_agree e _ _ _ (source_unitary U hU) (source_unitary B hB)
    _ (family_valid F hF U B hU hB body hb j a) _ _ ω b n

theorem success (e : PublicFramedAmplificationCandidate.Work H ≃ Fin D)
    (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H)
    (a : ℚ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hlow : (a : ℝ)^2 ≤ MeasureProb (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) Finset.univ) :
    (1/4 : ℝ) ≤ instrumentProb (instrument e F hF U B hU hB body hb j a)
      (outerProduct (Ket (e (Sum.inl (false,j))))) true := by
  change (1/4 : ℝ) ≤ instrumentProb (SampledReindexedInstrumentCandidate.binary e _ _ _ _ _ _ _ _) _ true
  rw [SampledReindexedInstrumentCandidate.probability]
  have h := PublicFramedAmplificationCandidate.uniform_success F hF U B hU hB body hb j a ha ha1 hlow
  simpa only [PublicAmplificationWindowCandidate.size,Nat.cast_pow,Nat.cast_ofNat] using! h

theorem conditional_density (e : PublicFramedAmplificationCandidate.Work H ≃ Fin D)
    (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H)
    (a : ℚ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hlow : (a : ℝ)^2 ≤ MeasureProb (Fᴴ *ᵥ preparedAAState (evaluatePrepared U B body) j) Finset.univ)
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
  obtain ⟨χ,hχ,_,hχden⟩ := PublicFramedAmplificationCandidate.decoded_output F hF U B hU hB body hb j a ha ha1 hlow
    (bitVecEquiv (PublicAmplificationWindowCandidate.bits a) ω).val hp
  have he : φ=PublicFramedAmplificationCandidate.outputFrame F *ᵥ χ := Option.some.inj (hφ.symm.trans hχ)
  erw [hden]
  rw [he,PureBranchDensityCandidate.outer_image,hχden]

#print axioms actual_records
#print axioms success
#print axioms conditional_density
end Qatlib.SampledPublicAmplificationCandidate
