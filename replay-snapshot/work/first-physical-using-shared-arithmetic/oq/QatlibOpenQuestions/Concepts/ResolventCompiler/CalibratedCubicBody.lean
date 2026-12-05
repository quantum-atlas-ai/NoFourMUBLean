import QatlibOpenQuestions.Concepts.ResolventCompiler.GainCalibration
import QatlibOpenQuestions.Concepts.ResolventCompiler.CubicSpectralWindow
import QatlibOpenQuestions.Concepts.ResolventCompiler.ActualSymmetrization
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
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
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
/-!
Generic candidate retained in this OQ source PR. Continuous functional calculus
is proof-only; no spectral data are circuit inputs. These results do not yet
connect the finite inverse-series truncation, merged coefficient table or the
original CARE chain. Known macros retain their public-implementation costs.
-/
set_option autoImplicit false
namespace Qatlib.CalibratedCubicBodyCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral GainCalibrationCandidate
open RationalAttenuationCandidate FiniteScaleEightCandidate
open CubicHermitianResponseCandidate CubicSpectralWindowCandidate ActualSymmetrizationCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def attenuation (γ : ℚ) : Matrix Bool Bool ℂ :=
  rotation ((calibrationData γ).1.1 : ℝ) ((calibrationData γ).1.2 : ℝ)

theorem attenuation_unitary (γ : ℚ) : attenuation γ ∈ Matrix.unitaryGroup Bool ℂ := by
  apply rotation_unitary
  exact_mod_cast (show (calibrationData γ).1.1^2+(calibrationData γ).1.2^2=1 by
    rw [calibrationData_value]; exact rationalPayoffCS_circle _ _)

noncomputable def body (γ : ℚ) (R : Matrix H I ℂ) (cs : List (AdjointStep H)) :
    List (AdjointStep (Bool × H)) :=
  scaleEightLevels (scaleEightFrame R) (loopExponent γ) (liftWord (attenuation γ) cs)

noncomputable def response (γ : ℚ) (N : Matrix I I ℂ) : Matrix I I ℂ :=
  matrixIter ((actualCos γ : ℝ) • N) (loopExponent γ)

/-- One actual rational attenuation followed by the literal cubic expansions.
Only the exact response is encoded; the inverse function below is proof-only. -/
theorem body_consumer (γ : ℚ) (hγ : 1 ≤ γ)
    (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (R : Matrix H I ℂ) (hR : IsIsometry R) (cs : List (AdjointStep H))
    (hcs : WellFormedAdjointCircuit cs) (N : Matrix I I ℂ) (hN : N.IsHermitian)
    (hc : compress R (evaluate O cs) R=N) (hn : (γ : ℝ)*‖N‖ ≤ 17/32) :
    WellFormedAdjointCircuit (body γ R cs) ∧
      ProjectedUnitaryEncoding (response γ N)
        (evaluate (TensorGate (1 : Matrix Bool Bool ℂ) O) (body γ R cs))
        (scaleEightFrame R) (scaleEightFrame R) ∧
      (response γ N).IsHermitian ∧ ‖response γ N‖ ≤ 15/16 ∧
      cfc (inverseResponse (loopDegree γ) (effectiveGain γ)) (response γ N)=(γ : ℝ) • N ∧
      adjointQueryCount (body γ R cs)=loopDegree γ*adjointQueryCount cs ∧
      adjointGateCount (body γ R cs)+2=loopDegree γ*(adjointGateCount cs+3) := by
  have hp := calibrated_parameters γ hγ
  have hcpos : (0 : ℝ) < actualCos γ := by exact_mod_cast hp.1
  have hk : (32 : ℝ) ≤ effectiveGain γ := by exact_mod_cast hp.2.2.2.2.1
  have he : (effectiveGain γ : ℝ)*(actualCos γ : ℝ)=(γ : ℝ) := by
    exact_mod_cast hp.2.2.2.2.2.1
  have hr : (32/65 : ℝ) ≤ (effectiveGain γ : ℝ)/(3 : ℝ)^loopExponent γ := by
    have hh : (32/65 : ℝ) ≤ (effectiveGain γ : ℝ)/(loopDegree γ : ℝ) := by
      have hcast := (Rat.cast_le (K := ℝ)).mpr hp.2.2.1
      push_cast at hcast
      exact hcast
    simpa only [loopDegree,Nat.cast_pow,Nat.cast_ofNat] using! hh
  have hX : ((actualCos γ : ℝ) • N).IsHermitian := hN.smul (by simp)
  have hXn : (effectiveGain γ : ℝ)*‖(actualCos γ : ℝ) • N‖ ≤ 17/32 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hcpos,← mul_assoc,he]
    exact hn
  have hR' := scaleEightFrame_isometry R hR
  have hl := liftWord_properties (attenuation γ) (attenuation_unitary γ) O cs hcs
  have hw := levels_properties (scaleEightFrame R) hR'
    (liftWord (attenuation γ) cs) hl.1 (loopExponent γ)
  have hcomp : compress (scaleEightFrame R)
      (evaluate (TensorGate (1 : Matrix Bool Bool ℂ) O) (liftWord (attenuation γ) cs))
      (scaleEightFrame R)=(actualCos γ : ℝ) • N := by
    rw [hl.2.1,scaleEightFrame_compress,hc]
    ext i j
    simp [attenuation,RationalAttenuationCandidate.rotation,actualCos,Matrix.smul_apply,Complex.real_smul]
  have hO' := tensorGate_unitary (Submonoid.one_mem (Matrix.unitaryGroup Bool ℂ)) hO
  refine ⟨hw.1,⟨hw.1.evaluate_unitary hO',hR',hR',?_⟩,
    matrixIter_hermitian _ hX _,matrixIter_window _ hX _ _ hk hr hXn,?_,?_,?_⟩
  · exact levels_compression _ hO' _ hR' _ hl.1 _ hX hcomp _
  · have hh := inverseResponse_matrixIter _ hX (loopExponent γ) _ hk hr hXn
    dsimp only [response]
    rw [loopDegree,Nat.cast_pow,Nat.cast_ofNat]
    rw [hh,smul_smul,he]
  · exact hw.2.1.trans (by rw [hl.2.2.1]; rfl)
  · exact hw.2.2.trans (by rw [hl.2.2.2]; rfl)

noncomputable def rawBody (γ : ℚ) (F : Matrix H I ℂ) :
    List (AdjointStep (Bool × (Bool × H))) :=
  body γ (tagFrame false F) (symWord [.forward])

omit [Fintype I] [DecidableEq I] in
theorem hermitianPart_smul (r : ℝ) (A : Matrix I I ℂ) :
    hermitianPart (r • A)=r • hermitianPart A := by
  simp only [hermitianPart,Matrix.conjTranspose_smul,star_trivial,← smul_add,smul_comm r (1/2 : ℝ)]

/-- Paid physical source bias gives the window for the actual symmetrized
compression, without assuming that the raw compression is Hermitian. -/
theorem symmetrized_paid_window (γ : ℚ) (hγ : 1 ≤ γ)
    (A T : Matrix I I ℂ) (hT : T.IsHermitian) (hTn : ‖T‖ ≤ 1/2)
    (hbias : ‖(γ : ℝ) • A-T‖ ≤ 1/32) :
    ‖(γ : ℝ) • hermitianPart A-T‖ ≤ 1/32 ∧
      (γ : ℝ)*‖hermitianPart A‖ ≤ 17/32 := by
  have he := (hermitianPart_error ((γ : ℝ) • A) T hT).trans hbias
  rw [hermitianPart_smul] at he
  refine ⟨he,?_⟩
  have hn := norm_add_le ((γ : ℝ) • hermitianPart A-T) T
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ γ by exact_mod_cast (show (0 : ℚ) ≤ γ by linarith))] at hn
  linarith

/-- The source word consists solely of one forward raw query; the actual
symmetrization, finite calibration and cubic expansions are all charged. -/
theorem rawBody_consumer (γ : ℚ) (hγ : 1 ≤ γ)
    (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (F : Matrix H I ℂ) (hF : IsIsometry F)
    (T : Matrix I I ℂ) (hT : T.IsHermitian) (hTn : ‖T‖ ≤ 1/2)
    (hbias : ‖(γ : ℝ) • compress F O F-T‖ ≤ 1/32) :
    let N := hermitianPart (compress F O F)
    let R := scaleEightFrame (tagFrame false F)
    WellFormedAdjointCircuit (rawBody γ F) ∧
      ProjectedUnitaryEncoding (response γ N)
        (evaluate (TensorGate (1 : Matrix Bool Bool ℂ) (controlOracle O)) (rawBody γ F)) R R ∧
      (response γ N).IsHermitian ∧ ‖response γ N‖ ≤ 15/16 ∧
      cfc (inverseResponse (loopDegree γ) (effectiveGain γ)) (response γ N)=(γ : ℝ) • N ∧
      adjointQueryCount (rawBody γ F)=2*loopDegree γ ∧
      adjointGateCount (rawBody γ F)=7*loopDegree γ-2 := by
  try dsimp only
  have hseed : WellFormedAdjointCircuit ([.forward] : List (AdjointStep H)) := by simp
  have he : compress (tagFrame false F)
      (evaluate (controlOracle O) (symWord [.forward]))
      (tagFrame false F)=hermitianPart (compress F O F) := by
    simpa only [evaluate,instructionMatrix,Matrix.mul_one] using! symWord_compress O [.forward] F
  have h := body_consumer γ hγ (controlOracle O) (controlOracle_unitary hO)
    (tagFrame false F) (tagFrame_isIsometry _ _ hF)
    (symWord [.forward]) (symWord_wellFormed _ hseed) _ (hermitianPart_hermitian _) he
    (symmetrized_paid_window γ hγ _ T hT hTn hbias).2
  have hcounts := symWord_counts ([.forward] : List (AdjointStep H))
  norm_num only [adjointQueryCount,adjointGateCount] at hcounts
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_,?_⟩
  · simpa only [hcounts.1,mul_comm] using! h.2.2.2.2.2.1
  · have hg := h.2.2.2.2.2.2
    rw [hcounts.2] at hg
    change adjointGateCount (rawBody γ F)+2=loopDegree γ*(4+3) at hg
    omega

#print axioms body_consumer
#print axioms rawBody_consumer
end Qatlib.CalibratedCubicBodyCandidate
