import QatlibOpenQuestions.Concepts.ResolventCompiler.DirectHamiltonianSandwich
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
/-!
OQ source-PR candidate. A fixed affine map separates the bounded spectral
sectors of the typed balanced family. The scalar hypotheses are explicit;
this lemma does not manufacture a spectral certificate from arbitrary input.
-/
set_option autoImplicit false
namespace Qatlib.LinearDiskMapCandidate

noncomputable def map (z : ℂ) : ℂ := 1-(16/9 : ℂ)*z

theorem normSq_map (z : ℂ) :
    Complex.normSq (map z)=1-(32/9 : ℝ)*z.re+(256/81 : ℝ)*Complex.normSq z := by
  simp [map,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem inside (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1/4) (z : ℂ)
    (hre : u/4 ≤ z.re) (hn : Complex.normSq z ≤ 17*u^2/32) :
    ‖map z‖ ≤ 1-u/16 := by
  have hsq := normSq_map z
  have hn2 : ‖map z‖^2=Complex.normSq (map z) := Complex.sq_norm _
  have hu2 : u^2 ≤ u/4 := by nlinarith
  have hupper : ‖map z‖^2 ≤ 1-38*u/81 := by nlinarith
  have hp : 0 ≤ 1-u/16 := by linarith
  nlinarith [norm_nonneg (map z),sq_nonneg u]

theorem outside_inverse (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1/4) (z : ℂ)
    (hre : z.re ≤ -u/4) :
    1+u/8 ≤ ‖map z‖ ∧ ‖(map z)⁻¹‖ ≤ 1-u/16 := by
  have hsq := normSq_map z
  have hn2 : ‖map z‖^2=Complex.normSq (map z) := Complex.sq_norm _
  have hu2 : u^2 ≤ u/4 := by nlinarith
  have hlower : 1+8*u/9 ≤ ‖map z‖^2 := by nlinarith [Complex.normSq_nonneg z]
  have hr : 1+u/8 ≤ ‖map z‖ := by nlinarith [norm_nonneg (map z)]
  refine ⟨hr,?_⟩
  rw [norm_inv]
  apply (inv_le_iff_one_le_mul₀ (show 0 < ‖map z‖ by linarith)).2
  have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1-u/16 by linarith)
  nlinarith

#print axioms inside
#print axioms outside_inverse
end Qatlib.LinearDiskMapCandidate
