import QatlibOpenQuestions.Concepts.ResolventCompiler.ThreeStageRecordBound
import QatlibOpenQuestions.Concepts.ResolventCompiler.PublicFramedAmplification
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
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
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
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

/-! OQ local candidate. Finite uniform means of the actual coherent
stage masses satisfy the good-record argument. The upper bound uses
the real expanded word's unitarity and a binary success event. -/
set_option autoImplicit false
namespace Qatlib.UniformThreeStageProbabilityCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral TwoFrameBridgeCandidate

noncomputable def mean (n : ℕ) (f : Fin n → ℝ) : ℝ := (∑ i, f i)/(n : ℝ)
noncomputable def weight (n : ℕ) : Fin n → ℝ := fun _ => (n : ℝ)⁻¹

theorem weight_nonneg (n : ℕ) (i : Fin n) : 0 ≤ weight n i := by unfold weight; positivity
theorem weight_sum (n : ℕ) (hn : 0 < n) : ∑ i, weight n i=1 := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [weight,nsmul_eq_mul,hne]
theorem weighted_mean (n : ℕ) (f : Fin n → ℝ) : ∑ i, weight n i*f i=mean n f := by
  simp only [weight,mean,← Finset.mul_sum]
  ring
theorem mean_nonneg (n : ℕ) (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ mean n f := by
  exact div_nonneg (Finset.sum_nonneg (fun i _ => hf i)) (Nat.cast_nonneg n)

theorem three_stage (m₁ m₂ m₃ : ℕ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (p : Fin m₁ → ℝ) (q : Fin m₁ → Fin m₂ → ℝ) (r : Fin m₁ → Fin m₂ → Fin m₃ → ℝ)
    (hp : ∀ i, p i ≤ 1) (hq : ∀ i j, q i j ≤ 1) (hr : ∀ i j k, 0 ≤ r i j k)
    (hfirst : 1/4 ≤ mean m₁ p)
    (hsecond : ∀ i, 1/8 ≤ p i → 1/4 ≤ mean m₂ (q i))
    (hthird : ∀ i j, 1/8 ≤ q i j → 1/4 ≤ mean m₃ (r i j)) :
    (1/196 : ℝ) ≤ mean m₁ (fun i => mean m₂ (fun j => mean m₃ (r i j))) := by
  have h := ThreeStageRecordBoundCandidate.three_stage (weight m₁) (weight m₂) p q (fun i j => mean m₃ (r i j))
    (weight_nonneg m₁) (weight_sum m₁ hm₁) (weight_nonneg m₂) (weight_sum m₂ hm₂)
    hp hq (fun i j => mean_nonneg m₃ _ (hr i j))
    (by simpa only [weighted_mean] using hfirst)
    (fun i hi => by simpa only [weighted_mean] using hsecond i hi)
    (fun i j _ hj => hthird i j hj)
  simpa only [weighted_mean] using h

theorem public_mass_upper {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    (F : Matrix H I ℂ) (hF : IsIsometry F) (U B : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (k : ℕ) :
    ProjectiveBranchMass (Projector (PublicFramedAmplificationCandidate.successSet H)) true
      (ApplyGate (evaluatePrepared (PublicFramedAmplificationCandidate.query U) (PublicFramedAmplificationCandidate.query B)
        (PublicFramedAmplificationCandidate.program F body j k)) (Ket (Sum.inl (false,j)))) ≤ 1 := by
  have hv := (PublicFramedAmplificationCandidate.consumer F hF U B hU hB body hb j k).1.evaluate_unitary
    (doubledWiring.unitary _ (parallelOracle_unitary hU)) (doubledWiring.unitary _ (parallelOracle_unitary hB))
  rw [PreparedBinaryBranchCandidate.binary_mass]
  exact measureProb_le_one (normalized_applyGate hv (normalized_ket _)) _

#print axioms weight_sum
#print axioms weighted_mean
#print axioms three_stage
#print axioms public_mass_upper
end Qatlib.UniformThreeStageProbabilityCandidate
