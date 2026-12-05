import QatlibOpenQuestions.Concepts.ResolventCompiler.LinearDiskMap
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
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
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.Quadrature
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.NonNormalSpec.ResolventWord
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. Scalar inverse and node bounds under the
inside/outside-inverse disk gap. The outside branch explicitly excludes
zero; total inversion at zero is not a spectral certificate. -/
set_option autoImplicit false
namespace Qatlib.DiskReciprocalScalarCandidate

theorem inverse_bound (w : ℂ) (q : ℝ) (hq : q < 1) (hw : ‖w‖ ≤ q) :
    1-w≠0 ∧ ‖(1-w)⁻¹‖ ≤ (1-q)⁻¹ := by
  have hr : 1-‖w‖ ≤ ‖1-w‖ := by simpa using! norm_sub_norm_le (1 : ℂ) w
  have hd : 0 < ‖1-w‖ := by linarith
  refine ⟨norm_pos_iff.mp hd,?_⟩
  rw [norm_inv]
  exact (inv_le_inv₀ hd (by linarith : 0 < 1-q)).2 (by linarith)

theorem power_norm_bound (z : ℂ) (a : ℝ) (hz : ‖z‖ ≤ a) (n : ℕ) : ‖z^n‖ ≤ a^n := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hz n

theorem inside_moment (z : ℂ) (n m : ℕ) (q : ℝ) (hz : ‖z‖ ≤ 1)
    (hq : q < 1) (hp : ‖z^n‖ ≤ q) : ‖z^m*(1-z^n)⁻¹‖ ≤ (1-q)⁻¹ := by
  have hi := (inverse_bound (z^n) q hq hp).2
  calc
    _ = ‖z‖^m*‖(1-z^n)⁻¹‖ := by rw [norm_mul,norm_pow]
    _ ≤ 1*(1-q)⁻¹ := mul_le_mul (pow_le_one₀ (norm_nonneg _) hz) hi (norm_nonneg _) (by norm_num)
    _ = _ := one_mul _

theorem inside_error (w : ℂ) (q : ℝ) (hq : q < 1) (hw : ‖w‖ ≤ q) :
    ‖(1-w)⁻¹-1‖ ≤ q/(1-q) := by
  have hi := inverse_bound w q hq hw
  have he : (1-w)⁻¹-1=w*(1-w)⁻¹ := by field_simp [hi.1]; ring
  rw [he,norm_mul]
  exact (mul_le_mul hw hi.2 (norm_nonneg _) ((norm_nonneg _).trans hw)).trans_eq (by ring)

theorem inside_node (z ζ : ℂ) (δ : ℝ) (hδ : 0 < δ) (hz : ‖z‖ ≤ 1-δ) (hζ : ‖ζ‖=1) :
    1-ζ*z≠0 ∧ ‖(1-ζ*z)⁻¹‖ ≤ δ⁻¹ := by
  have hi := inverse_bound (ζ*z) (1-δ) (by linarith) (by simpa only [norm_mul,hζ,one_mul] using! hz)
  simpa only [show (1 : ℝ)-(1-δ)=δ by ring] using! hi

theorem outside_node (z ζ : ℂ) (δ : ℝ) (hδ : 0 < δ) (hz : z≠0)
    (hzi : ‖z⁻¹‖ ≤ 1-δ) (hζ : ‖ζ‖=1) :
    1-ζ*z≠0 ∧ ‖(1-ζ*z)⁻¹‖ ≤ δ⁻¹ := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [norm_inv] at hzi
  have hh : 1 ≤ (1-δ)*‖z‖ := (inv_le_iff_one_le_mul₀ hzpos).mp hzi
  have hn : 1 ≤ ‖z‖ := by nlinarith [mul_nonneg hδ.le hzpos.le]
  have hd : δ ≤ ‖z‖-1 := by nlinarith
  have hr : ‖z‖-1 ≤ ‖1-ζ*z‖ := by
    have h := norm_sub_norm_le (ζ*z) (1 : ℂ)
    simpa only [norm_mul,hζ,one_mul,norm_one,norm_sub_rev] using! h
  have hden : 0 < ‖1-ζ*z‖ := hδ.trans_le (hd.trans hr)
  refine ⟨norm_pos_iff.mp hden,?_⟩
  rw [norm_inv]
  exact (inv_le_inv₀ hden hδ).2 (hd.trans hr)

theorem outside_inverse_identity (z : ℂ) (hz : z≠0) (n : ℕ) :
    (1-z^n)⁻¹= -((z⁻¹)^n*(1-(z⁻¹)^n)⁻¹) := by
  have hp : z^n*(z⁻¹)^n=1 := by rw [← mul_pow,mul_inv_cancel₀ hz,one_pow]
  have hd : 1-z^n= -(z^n)*(1-(z⁻¹)^n) := by
    calc
      _ = z^n*(z⁻¹)^n-z^n := by rw [hp]
      _ = _ := by ring
  rw [hd,mul_inv_rev,inv_neg,← inv_pow]
  ring

theorem outside_moment_identity (z : ℂ) (hz : z≠0) (n m : ℕ) (hm : m ≤ n) :
    z^m*(1-z^n)⁻¹= -((z⁻¹)^(n-m)*(1-(z⁻¹)^n)⁻¹) := by
  have hp : z^n=z^m*z^(n-m) := by rw [← pow_add,Nat.add_sub_of_le hm]
  have hc : z^m*(z⁻¹)^n=(z⁻¹)^(n-m) := by
    rw [inv_pow,hp,mul_inv_rev,inv_pow]
    field_simp
  rw [outside_inverse_identity z hz n]
  calc
    _ = -(z^m*(z⁻¹)^n*(1-(z⁻¹)^n)⁻¹) := by ring
    _ = _ := by rw [hc]

theorem outside_moment (z : ℂ) (hz : z≠0) (n m : ℕ) (hm : m ≤ n) (q : ℝ)
    (hzi : ‖z⁻¹‖ ≤ 1) (hq : q < 1) (hp : ‖(z⁻¹)^n‖ ≤ q) :
    ‖z^m*(1-z^n)⁻¹‖ ≤ (1-q)⁻¹ := by
  rw [outside_moment_identity z hz n m hm,norm_neg]
  exact inside_moment (z⁻¹) n (n-m) q hzi hq hp

theorem outside_error (z : ℂ) (hz : z≠0) (n : ℕ) (q : ℝ) (hq : q < 1)
    (hp : ‖(z⁻¹)^n‖ ≤ q) : ‖(1-z^n)⁻¹‖ ≤ q/(1-q) := by
  have hi := inverse_bound ((z⁻¹)^n) q hq hp
  rw [outside_inverse_identity z hz n,norm_neg,norm_mul]
  exact (mul_le_mul hp hi.2 (norm_nonneg _) ((norm_nonneg _).trans hp)).trans_eq (by ring)

#print axioms inside_moment
#print axioms inside_error
#print axioms outside_node
#print axioms outside_moment
#print axioms outside_error
end Qatlib.DiskReciprocalScalarCandidate
