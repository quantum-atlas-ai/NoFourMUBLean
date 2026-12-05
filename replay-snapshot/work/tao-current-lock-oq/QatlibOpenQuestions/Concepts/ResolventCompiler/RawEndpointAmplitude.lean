module

public import Qatlib.Concepts.AmplitudeCore.PreparedReadout.PreparedAmplitudeEstimation
public import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
public import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
public import Qatlib.Concepts.BlockEncoding.LinearCombination

@[expose] public section

open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit

/-! OQ local candidate. The actual all-clean source endpoint test has
amplitude equal to one entry of its compression. Full operator-norm
source accuracy controls its scalar bias by the reverse triangle
inequality; no separate amplitude oracle or spectral evidence is used. -/
set_option autoImplicit false
namespace Qatlib.RawEndpointAmplitudeCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem singleton_amplitude (O : Matrix I I ℂ) (j q : I) :
    Real.sqrt (MeasureProb (preparedAAState O j) {q})=‖O q j‖ := by
  simp only [MeasureProb,Finset.sum_singleton,BornProb,preparedAAState,ApplyGate,mulVec_ket_apply]
  exact Real.sqrt_sq (norm_nonneg _)

theorem operator_entry (A : Matrix I I ℂ) (i j : I) : ‖A i j‖ ≤ ‖A‖ := by
  have hk : ‖toEuclidean_fromVec (Ket j)‖=1 := by
    have hs : ‖toEuclidean_fromVec (Ket j)‖^2=1 := by
      rw [norm_toEuclidean_sq_eq_re_inner,(normalized_iff_inner_self _).mp (normalized_ket j)]
      rfl
    nlinarith [norm_nonneg (toEuclidean_fromVec (Ket j))]
  have hn := l2_norm_mulVec_fromVec_le A (Ket j)
  rw [hk,mul_one] at hn
  have hi := PiLp.norm_apply_le (toEuclidean_fromVec (A*ᵥKet j)) i
  change ‖(A*ᵥKet j) i‖ ≤ ‖toEuclidean_fromVec (A*ᵥKet j)‖ at hi
  rw [mulVec_ket_apply] at hi
  exact hi.trans hn

theorem corner_entry (O : Matrix (K × I) (K × I) ℂ) (seed : K) (i j : I) :
    compress (encodingFiber seed) O (encodingFiber seed) i j=O (seed,i) (seed,j) := by
  simp [compress,encodingFiber,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    ite_and,apply_ite,ite_mul]

theorem physical_bias (O : Matrix (K × I) (K × I) ℂ) (seed : K) (A : Matrix I I ℂ)
    (ξ : ℝ) (herr : ‖compress (encodingFiber seed) O (encodingFiber seed)-A‖ ≤ ξ) (j q : I) :
    |Real.sqrt (MeasureProb (preparedAAState O (seed,j)) {(seed,q)})-‖A q j‖| ≤ ξ := by
  rw [singleton_amplitude]
  have he : ‖O (seed,q) (seed,j)-A q j‖ ≤ ξ := by
    calc
      _ = ‖(compress (encodingFiber seed) O (encodingFiber seed)-A) q j‖ := by
        rw [Matrix.sub_apply,corner_entry]
      _ ≤ ‖compress (encodingFiber seed) O (encodingFiber seed)-A‖ := operator_entry _ q j
      _ ≤ ξ := herr
  exact (abs_norm_sub_norm_le _ _).trans he

#print axioms singleton_amplitude
#print axioms operator_entry
#print axioms corner_entry
#print axioms physical_bias
end Qatlib.RawEndpointAmplitudeCandidate
