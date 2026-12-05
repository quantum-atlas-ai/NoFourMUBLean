import QatlibOpenQuestions.Concepts.ResolventCompiler.TripleWindowIndex
import QatlibOpenQuestions.Concepts.ResolventCompiler.SampledReindexedInstrument
import QatlibOpenQuestions.Concepts.ResolventCompiler.ExecutionLedgerTransport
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

/-! OQ local candidate. One exact fair-bit execution chooses three
public window indices and runs their complete coherent word followed
by one binary measurement. The joint instrument retains its quantum
branch. Means and costs are transported before conditioning on success. -/
set_option autoImplicit false
namespace Qatlib.SampledTripleWindowCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open UniformThreeStageProbabilityCandidate
open scoped ENNReal

variable {H : Type} [Fintype H] [DecidableEq H] {D : ℕ}

def family (s₁ s₂ s₃ : ℕ)
    (words : Fin (2^s₁) → Fin (2^s₂) → Fin (2^s₃) → List (PreparedStep H))
    (k : Fin (2^(s₁+s₂+s₃))) : List (PreparedStep H) :=
  let t := TripleWindowIndexCandidate.split s₁ s₂ s₃ k
  words t.1 t.2.1 t.2.2

theorem family_valid (s₁ s₂ s₃ : ℕ)
    (words : Fin (2^s₁) → Fin (2^s₂) → Fin (2^s₃) → List (PreparedStep H))
    (hw : ∀ k₁ k₂ k₃, PreparedCircuitValid (words k₁ k₂ k₃)) (k : Fin (2^(s₁+s₂+s₃))) :
    PreparedCircuitValid (family s₁ s₂ s₃ words k) := hw _ _ _

noncomputable def joint (e : H ≃ Fin D) (s₁ s₂ s₃ : ℕ) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (words : Fin (2^s₁) → Fin (2^s₂) → Fin (2^s₃) → List (PreparedStep H))
    (hw : ∀ k₁ k₂ k₃, PreparedCircuitValid (words k₁ k₂ k₃)) (S : Finset H) :=
  SampledReindexedInstrumentCandidate.joint e (s₁+s₂+s₃) U B hU hB
    (family s₁ s₂ s₃ words) (family_valid s₁ s₂ s₃ words hw) S

noncomputable def instrument (e : H ≃ Fin D) (s₁ s₂ s₃ : ℕ) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (words : Fin (2^s₁) → Fin (2^s₂) → Fin (2^s₃) → List (PreparedStep H))
    (hw : ∀ k₁ k₂ k₃, PreparedCircuitValid (words k₁ k₂ k₃)) (S : Finset H) :=
  Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument.forgetRecord (joint e s₁ s₂ s₃ U B hU hB words hw S)

noncomputable def execution (s₁ s₂ s₃ : ℕ) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (words : Fin (2^s₁) → Fin (2^s₂) → Fin (2^s₃) → List (PreparedStep H))
    (hw : ∀ k₁ k₂ k₃, PreparedCircuitValid (words k₁ k₂ k₃)) (S : Finset H) (j : H) :=
  SampledBinaryRecordsCandidate.run (s₁+s₂+s₃) U B hU hB
    (family s₁ s₂ s₃ words) (family_valid s₁ s₂ s₃ words hw) (Projector S) (projector_isOrthogonalProjector S) j

theorem actual_records (e : H ≃ Fin D) (s₁ s₂ s₃ : ℕ) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (words : Fin (2^s₁) → Fin (2^s₂) → Fin (2^s₃) → List (PreparedStep H))
    (hw : ∀ k₁ k₂ k₃, PreparedCircuitValid (words k₁ k₂ k₃)) (S : Finset H) (j : H)
    (ω : Reg (s₁+s₂+s₃)) (b : Bool) (n : ℕ) :
    execution s₁ s₂ s₃ U B hU hB words hw S j (ω,b,n)=
      if n=s₁+s₂+s₃ then ENNReal.ofReal
        (instrumentProb (joint e s₁ s₂ s₃ U B hU hB words hw S) (outerProduct (Qatlib.Foundations.PureStateMath.Ket (e j))) (ω,b)) else 0 :=
  SampledReindexedInstrumentCandidate.actual_records_agree e _ U B hU hB _ _ S j ω b n

theorem probability (e : H ≃ Fin D) (s₁ s₂ s₃ : ℕ) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (words : Fin (2^s₁) → Fin (2^s₂) → Fin (2^s₃) → List (PreparedStep H))
    (hw : ∀ k₁ k₂ k₃, PreparedCircuitValid (words k₁ k₂ k₃)) (S : Finset H) (j : H) (b : Bool) :
    instrumentProb (instrument e s₁ s₂ s₃ U B hU hB words hw S) (outerProduct (Qatlib.Foundations.PureStateMath.Ket (e j))) b=
      mean (2^s₁) (fun k₁ => mean (2^s₂) (fun k₂ => mean (2^s₃) (fun k₃ =>
        ProjectiveBranchMass (Projector S) b (ApplyGate (evaluatePrepared U B (words k₁ k₂ k₃)) (Qatlib.Foundations.PureStateMath.Ket j))))) := by
  change instrumentProb (SampledReindexedInstrumentCandidate.binary e _ _ _ _ _ _ _ _) _ b=_
  rw [SampledReindexedInstrumentCandidate.probability]
  exact TripleWindowIndexCandidate.mean_split s₁ s₂ s₃ (fun k₁ k₂ k₃ =>
    ProjectiveBranchMass (Projector S) b (ApplyGate (evaluatePrepared U B (words k₁ k₂ k₃)) (Qatlib.Foundations.PureStateMath.Ket j)))

theorem record_marginal (s₁ s₂ s₃ : ℕ) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (words : Fin (2^s₁) → Fin (2^s₂) → Fin (2^s₃) → List (PreparedStep H))
    (hw : ∀ k₁ k₂ k₃, PreparedCircuitValid (words k₁ k₂ k₃)) (S : Finset H) (j : H) :
    (execution s₁ s₂ s₃ U B hU hB words hw S j).map Prod.fst=
      PMF.uniformOfFintype' (Reg (s₁+s₂+s₃)) := by
  unfold execution SampledBinaryRecordsCandidate.run
  rw [PMF.map_bind]
  simp only [PMF.map_comp,Function.comp_def]
  have hc (q : PMF Bool) (x : Reg (s₁+s₂+s₃)) : q.map (fun _ => x)=PMF.pure x := PMF.map_const (p := q) (b := x)
  simp_rw [hc]
  exact fairBitsCosted_output _

theorem expectation (s₁ s₂ s₃ : ℕ) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (words : Fin (2^s₁) → Fin (2^s₂) → Fin (2^s₃) → List (PreparedStep H))
    (hw : ∀ k₁ k₂ k₃, PreparedCircuitValid (words k₁ k₂ k₃)) (S : Finset H) (j : H)
    (f : Fin (2^s₁) → Fin (2^s₂) → Fin (2^s₃) → ℝ) :
    ExecutionLedgerTransportCandidate.recordExpectation (execution s₁ s₂ s₃ U B hU hB words hw S j)
      (fun ω => let t := TripleWindowIndexCandidate.split s₁ s₂ s₃ (bitVecEquiv (s₁+s₂+s₃) ω)
        f t.1 t.2.1 t.2.2)=
      mean (2^s₁) (fun k₁ => mean (2^s₂) (fun k₂ => mean (2^s₃) (f k₁ k₂))) := by
  rw [ExecutionLedgerTransportCandidate.recordExpectation,record_marginal,
    ExecutionLedgerTransportCandidate.uniform_record_mean (s₁+s₂+s₃) (fun k =>
      let t := TripleWindowIndexCandidate.split s₁ s₂ s₃ k
      f t.1 t.2.1 t.2.2)]
  exact TripleWindowIndexCandidate.mean_split s₁ s₂ s₃ f

theorem word_expectation (s₁ s₂ s₃ : ℕ) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (words : Fin (2^s₁) → Fin (2^s₂) → Fin (2^s₃) → List (PreparedStep H))
    (hw : ∀ k₁ k₂ k₃, PreparedCircuitValid (words k₁ k₂ k₃)) (S : Finset H) (j : H)
    (cost : List (PreparedStep H) → ℝ) (z : ℝ)
    (hz : mean (2^s₁) (fun k₁ => mean (2^s₂) (fun k₂ => mean (2^s₃) (fun k₃ => cost (words k₁ k₂ k₃))))=z) :
    ExecutionLedgerTransportCandidate.recordExpectation (execution s₁ s₂ s₃ U B hU hB words hw S j)
      (fun ω => cost (family s₁ s₂ s₃ words (bitVecEquiv (s₁+s₂+s₃) ω)))=z :=
  (expectation s₁ s₂ s₃ U B hU hB words hw S j (fun k₁ k₂ k₃ => cost (words k₁ k₂ k₃))).trans hz

/-- Transport three costs from a uniform record marginal, independently of its implementation. -/
theorem word_expectations {H : Type} (s₁ s₂ s₃ : ℕ)
    (run : PMF (Reg (s₁+s₂+s₃) × Bool × ℕ))
    (hmarg : run.map Prod.fst = PMF.uniformOfFintype' (Reg (s₁+s₂+s₃)))
    (words : Fin (2^s₁) → Fin (2^s₂) → Fin (2^s₃) → List (PreparedStep H))
    (selected : Reg (s₁+s₂+s₃) → List (PreparedStep H))
    (hselected : selected = fun ω =>
      SampledTripleWindowCandidate.family s₁ s₂ s₃ words (bitVecEquiv (s₁+s₂+s₃) ω))
    (cost₁ cost₂ cost₃ : List (PreparedStep H) → ℝ) (z₁ z₂ z₃ : ℝ)
    (hz :
      mean (2^s₁) (fun k₁ => mean (2^s₂) (fun k₂ => mean (2^s₃) (fun k₃ => cost₁ (words k₁ k₂ k₃)))) = z₁ ∧
      mean (2^s₁) (fun k₁ => mean (2^s₂) (fun k₂ => mean (2^s₃) (fun k₃ => cost₂ (words k₁ k₂ k₃)))) = z₂ ∧
      mean (2^s₁) (fun k₁ => mean (2^s₂) (fun k₂ => mean (2^s₃) (fun k₃ => cost₃ (words k₁ k₂ k₃)))) = z₃) :
    ExecutionLedgerTransportCandidate.recordExpectation run
      (fun ω => cost₁ (selected ω)) = z₁ ∧
    ExecutionLedgerTransportCandidate.recordExpectation run
      (fun ω => cost₂ (selected ω)) = z₂ ∧
    ExecutionLedgerTransportCandidate.recordExpectation run
      (fun ω => cost₃ (selected ω)) = z₃ := by
  have one (cost : List (PreparedStep H) → ℝ) :
      ExecutionLedgerTransportCandidate.recordExpectation run (fun ω => cost (selected ω)) =
      mean (2^s₁) (fun k₁ => mean (2^s₂) (fun k₂ => mean (2^s₃) (fun k₃ => cost (words k₁ k₂ k₃)))) := by
    rw [hselected]
    change ExecutionLedgerTransportCandidate.recordExpectation run (fun ω =>
      let t := TripleWindowIndexCandidate.split s₁ s₂ s₃ (bitVecEquiv (s₁+s₂+s₃) ω)
      cost (words t.1 t.2.1 t.2.2)) = _
    rw [ExecutionLedgerTransportCandidate.recordExpectation,hmarg,
      ExecutionLedgerTransportCandidate.uniform_record_mean (s₁+s₂+s₃) (fun k =>
        let t := TripleWindowIndexCandidate.split s₁ s₂ s₃ k
        cost (words t.1 t.2.1 t.2.2))]
    exact TripleWindowIndexCandidate.mean_split s₁ s₂ s₃ (fun k₁ k₂ k₃ => cost (words k₁ k₂ k₃))
  exact ⟨(one cost₁).trans hz.1,(one cost₂).trans hz.2.1,(one cost₃).trans hz.2.2⟩

#print axioms actual_records
#print axioms probability
#print axioms record_marginal
#print axioms expectation
#print axioms word_expectation
#print axioms word_expectations
end Qatlib.SampledTripleWindowCandidate
