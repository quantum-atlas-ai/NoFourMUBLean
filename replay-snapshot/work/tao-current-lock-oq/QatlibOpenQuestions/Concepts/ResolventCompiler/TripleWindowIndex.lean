import QatlibOpenQuestions.Concepts.ResolventCompiler.UniformThreeStageProbability
import Mathlib.Logic.Equiv.Fin.Basic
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

/-! OQ local candidate. Split one fixed-length fair-bit index into
three independent public power-of-two windows. The map is computable;
the mean identity is exact and does not inspect quantum branch masses. -/
set_option autoImplicit false
namespace Qatlib.TripleWindowIndexCandidate
open UniformThreeStageProbabilityCandidate

def split (s₁ s₂ s₃ : ℕ) :
    Fin (2^(s₁+s₂+s₃)) ≃ Fin (2^s₁) × (Fin (2^s₂) × Fin (2^s₃)) :=
  (finCongr (by simp only [pow_add])).trans
    (finProdFinEquiv.symm.trans
      ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

theorem sum_split (s₁ s₂ s₃ : ℕ)
    (f : Fin (2^s₁) → Fin (2^s₂) → Fin (2^s₃) → ℝ) :
    (∑ k : Fin (2^(s₁+s₂+s₃)), f (split s₁ s₂ s₃ k).1 (split s₁ s₂ s₃ k).2.1 (split s₁ s₂ s₃ k).2.2)=
      ∑ k₁, ∑ k₂, ∑ k₃, f k₁ k₂ k₃ := by
  rw [Equiv.sum_comp (split s₁ s₂ s₃) (fun k => f k.1 k.2.1 k.2.2)]
  simp only [Fintype.sum_prod_type]

theorem mean_split (s₁ s₂ s₃ : ℕ)
    (f : Fin (2^s₁) → Fin (2^s₂) → Fin (2^s₃) → ℝ) :
    (∑ k : Fin (2^(s₁+s₂+s₃)), f (split s₁ s₂ s₃ k).1 (split s₁ s₂ s₃ k).2.1 (split s₁ s₂ s₃ k).2.2)/(2 : ℝ)^(s₁+s₂+s₃)=
      mean (2^s₁) (fun k₁ => mean (2^s₂) (fun k₂ => mean (2^s₃) (f k₁ k₂))) := by
  rw [sum_split]
  simp only [mean,Nat.cast_pow,Nat.cast_ofNat,← Finset.sum_div,div_div,pow_add]
  ring

#print axioms sum_split
#print axioms mean_split
end Qatlib.TripleWindowIndexCandidate
