module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteBalanceFactors

@[expose] public section

open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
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

/-! OQ local candidate. The public diagonal factor contracts each basis
amplitude by c or 1, so its actual unnormalized Born mass is bounded
below by c squared times the input mass, including zero vectors. -/
set_option autoImplicit false
namespace Qatlib.BalanceFactorMassCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral FiniteBalanceFactorsCandidate

variable {I : Type} [Fintype I] [DecidableEq I]

theorem diagonal_mass_lower (c : ℚ) (hc : 0 ≤ (c : ℝ)) (hc1 : (c : ℝ) ≤ 1)
    (pick : I → Bool) (ψ : QState I) :
    (c : ℝ)^2*MeasureProb ψ Finset.univ ≤ MeasureProb (diagonalFactor c pick *ᵥ ψ) Finset.univ := by
  unfold MeasureProb
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : BornProb (diagonalFactor c pick *ᵥ ψ) i=
      if pick i then (c : ℝ)^2*BornProb ψ i else BornProb ψ i := by
    have hv : (diagonalFactor c pick *ᵥ ψ) i=(if pick i then (c : ℂ) else 1)*ψ i := by
      simp [diagonalFactor,Matrix.mulVec,dotProduct,Matrix.diagonal_apply]
    simp only [BornProb,hv,← Complex.normSq_eq_norm_sq]
    cases pick i <;> simp [Complex.normSq_mul,Complex.normSq_ratCast,pow_two]
  rw [he]
  split_ifs
  · exact le_rfl
  · have hs : (c : ℝ)^2 ≤ 1 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hs (bornProb_nonneg ψ i)).trans_eq (one_mul _)

theorem normalized_mass_lower (c : ℚ) (hc : 0 ≤ (c : ℝ)) (hc1 : (c : ℝ) ≤ 1)
    (pick : I → Bool) (ψ : QState I) (hψ : Normalized ψ) :
    (c : ℝ)^2 ≤ MeasureProb (diagonalFactor c pick *ᵥ ψ) Finset.univ := by
  simpa only [measureProb_univ hψ,mul_one] using diagonal_mass_lower c hc hc1 pick ψ

#print axioms diagonal_mass_lower
#print axioms normalized_mass_lower
end Qatlib.BalanceFactorMassCandidate
