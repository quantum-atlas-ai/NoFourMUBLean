import QatlibOpenQuestions.Concepts.ResolventCompiler.SkewPrimitivePort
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
OQ source-PR candidate. This proves the stated matrix-macro interface, with
supplied controlled source access and paid input accuracy. Known-gate synthesis
and the original pencil/CARE consumers retain their separate obligations.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
namespace Qatlib.NormalizedSkewPortCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation SkewPortTargetCandidate SkewPrimitivePortCandidate
open GainCalibrationCandidate MergedPortBudgetCandidate
open scoped Matrix.Norms.L2Operator

local instance finiteFunctionDecidableEq (A B : Type) [Fintype A] [DecidableEq B] :
    DecidableEq (A → B) := Fintype.decidablePiFintype

variable {I : Type} [Fintype I] [DecidableEq I]

theorem skewCompletion_corner (A : Matrix I I ℂ) :
    compress (encodingFiber false) (skewCompletion A) (encodingFiber false)=A := by
  ext i j
  simp [compress_encodingFiber_eq,skewCompletion,tensorGate_apply,PauliX,permMatrix]

theorem initialized_corner_bound {H : Type} [Fintype H] [DecidableEq H]
    (F : Matrix H (Bool × I) ℂ) (hF : IsIsometry F)
    (U : Matrix H H ℂ) (A : Matrix I I ℂ) (ε : ℝ)
    (he : ‖U*F-F*skewCompletion A‖ ≤ ε) :
    ‖compress (F*encodingFiber false) U (F*encodingFiber false)-A‖ ≤ ε := by
  let R := encodingFiber (I := I) false
  have hR : IsIsometry R := encodingFiber_isIsometry false
  have hid : compress (F*R) U (F*R)-A=(F*R)ᴴ*(U*F-F*skewCompletion A)*R := by
    have hh : Fᴴ*F=1 := hF
    rw [Matrix.mul_sub,Matrix.sub_mul]
    have ht : (F*R)ᴴ*(F*skewCompletion A)*R=A := by
      simp only [Matrix.conjTranspose_mul,← Matrix.mul_assoc]
      rw [Matrix.mul_assoc Rᴴ Fᴴ F,hh,Matrix.mul_one]
      exact skewCompletion_corner A
    rw [ht]
    simp only [compress,Matrix.mul_assoc]
  change ‖compress (F*R) U (F*R)-A‖ ≤ ε
  rw [hid]
  have hleft : ‖(F*R)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact isometry_norm_le (Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hF hR)
  calc
    _ ≤ ‖(F*R)ᴴ‖*‖U*F-F*skewCompletion A‖*‖R‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1*‖U*F-F*skewCompletion A‖*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hleft (norm_nonneg _))
        (isometry_norm_le hR) (norm_nonneg _) (by positivity)
    _ ≤ ε := by simpa using! he

noncomputable def normalized (a : ℚ) (A : Matrix I I ℂ) := (a : ℝ)⁻¹ • A

omit [Fintype I] [DecidableEq I] in
theorem normalized_skew (a : ℚ) (A : Matrix I I ℂ) (hA : Aᴴ= -A) :
    (normalized a A)ᴴ= -normalized a A := by
  simp [normalized,Matrix.conjTranspose_smul,hA]

theorem normalized_norm (a : ℚ) (ha : 0 < a) (A : Matrix I I ℂ)
    (hAn : ‖A‖ ≤ (a : ℝ)/2) : ‖normalized a A‖ ≤ 1/2 := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  rw [normalized,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr haR)]
  calc
    _ ≤ (a : ℝ)⁻¹*((a : ℝ)/2) := mul_le_mul_of_nonneg_left hAn (by positivity)
    _ = _ := by field_simp

theorem normalized_bias (a : ℚ) (ha : 0 < a) (p : ℕ) (B A : Matrix I I ℂ)
    (he : ‖B-A‖ ≤ (a : ℝ)*(1/2 : ℝ)^p/32) :
    ‖((a⁻¹ : ℚ) : ℝ) • B-normalized a A‖ ≤ (1/2 : ℝ)^p/32 := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  rw [normalized,Rat.cast_inv,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr haR)]
  calc
    _ ≤ (a : ℝ)⁻¹*((a : ℝ)*(1/2 : ℝ)^p/32) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp

variable {K : Type} [Fintype K] [DecidableEq K]

/-- A complete-port converter for the actual skew drift at a public rational scale.
The physical input error is paid before normalization. No unknown matrix enters the program. -/
theorem normalized_skew_port (a : ℚ) (ha : 0 < a) (ha1 : a ≤ 1) (p : ℕ)
    (O : Matrix (K × I) (K × I) ℂ) (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ) (seed : K)
    (A : Matrix I I ℂ) (hA : Aᴴ= -A) (hAn : ‖A‖ ≤ (a : ℝ)/2)
    (hbias : ‖compress (encodingFiber seed) O (encodingFiber seed)-A‖ ≤
      (a : ℝ)*(1/2 : ℝ)^p/32) :
    WellFormedAdjointCircuit (program (I := I) a⁻¹ p seed) ∧
      IsIsometry (frame (I := I) p seed) ∧
      ‖(evaluate (query p (controlOracle O)) (program (I := I) a⁻¹ p seed)*frame (I := I) p seed-
        frame p seed*skewCompletion (normalized a A) : Matrix (SkewPort p K I) (Bool × I) ℂ)‖ ≤
          (7/8 : ℝ)*(1/2)^p ∧
      ‖(evaluate (query p (controlOracle O)) (adjointCircuit (program (I := I) a⁻¹ p seed))*
        frame (I := I) p seed-frame p seed*(skewCompletion (normalized a A))ᴴ :
          Matrix (SkewPort p K I) (Bool × I) ℂ)‖ ≤ (7/8 : ℝ)*(1/2)^p ∧
      BlockEncoding (normalized a A) (evaluate (query p (controlOracle O)) (program (I := I) a⁻¹ p seed))
        (frame p seed*encodingFiber false) (frame p seed*encodingFiber false) 1
        ((7/8 : ℝ)*(1/2)^p) ∧
      adjointQueryCount (program (I := I) a⁻¹ p seed)=54*loopDegree a⁻¹*totalDegree p ∧
      adjointGateCount (program (I := I) a⁻¹ p seed)=(405*loopDegree a⁻¹+108)*totalDegree p+161 := by
  have hgain : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr ha1
  have hc := skew_primitive_port a⁻¹ hgain p O hO seed (normalized a A)
    (normalized_skew a A hA) (normalized_norm a ha A hAn) (normalized_bias a ha p _ A hbias)
  have hf : IsIsometry (frame (I := I) p seed*encodingFiber false) :=
    Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hc.2.1 (encodingFiber_isIsometry false)
  have he := initialized_corner_bound (frame (I := I) p seed) hc.2.1
    (evaluate (query p (controlOracle O)) (program (I := I) a⁻¹ p seed))
    (normalized a A) ((7/8 : ℝ)*(1/2)^p) hc.2.2.1
  have hb : BlockEncoding (normalized a A)
      (evaluate (query p (controlOracle O)) (program (I := I) a⁻¹ p seed))
      (frame p seed*encodingFiber false) (frame p seed*encodingFiber false) 1
      ((7/8 : ℝ)*(1/2)^p) := by
    refine ⟨hc.1.evaluate_unitary ((queryWiring p).unitary _ (controlOracle_unitary hO)),
      hf,hf,by norm_num,by positivity,?_⟩
    simpa only [one_smul,norm_sub_rev] using! he
  exact ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hb,hc.2.2.2.2.1,hc.2.2.2.2.2.1⟩

#print axioms normalized_skew_port
end Qatlib.NormalizedSkewPortCandidate
