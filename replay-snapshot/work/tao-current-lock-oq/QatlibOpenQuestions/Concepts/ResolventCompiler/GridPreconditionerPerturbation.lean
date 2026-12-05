import QatlibOpenQuestions.Concepts.ResolventCompiler.DyadicGridPhase
import QatlibOpenQuestions.Concepts.ResolventCompiler.DyadicPreconditionerWord
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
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
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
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
/-! OQ source-PR candidate. Operator-norm perturbation from the actual
finite native phase/QFT matrices to the ideal DS preconditioner. Extra
control, PREP or hardware-synthesis errors are not included. -/
set_option autoImplicit false
namespace Qatlib.GridPreconditionerPerturbationCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem error (Z Z₀ : Matrix K K ℂ) (W W₀ T : Matrix (K × I) (K × I) ℂ)
    (M : Matrix I I ℂ) (hZ : ‖Z‖ ≤ 1) (hZ₀ : ‖Z₀‖ ≤ 1)
    (hW : ‖W‖ ≤ 1) (hW₀ : ‖W₀‖ ≤ 1) (hT : ‖T‖ ≤ 1)
    (hM : ‖M‖ ≤ 25/9) (δZ δW : ℝ)
    (heZ : ‖Z-Z₀‖ ≤ δZ) (heW : ‖W-W₀‖ ≤ δW) :
    ‖T*(W*(1-Matrix.kroneckerMap (· * ·) Z M)*Wᴴ)*T-
      T*(W₀*(1-Matrix.kroneckerMap (· * ·) Z₀ M)*W₀ᴴ)*T‖ ≤
      (25/9)*δZ+(68/9)*δW := by
  let D := 1-Matrix.kroneckerMap (· * ·) Z M
  let D₀ := 1-Matrix.kroneckerMap (· * ·) Z₀ M
  have hd (V : Matrix K K ℂ) (hV : ‖V‖ ≤ 1) :
      ‖(1 : Matrix (K × I) (K × I) ℂ)-Matrix.kroneckerMap (· * ·) V M‖ ≤ 34/9 := by
    have hk := (l2_norm_kronecker_le V M).trans
      (mul_le_mul hV hM (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))
    have hi : ‖(1 : Matrix (K × I) (K × I) ℂ)‖ ≤ 1 := l2_norm_unitary_le_one (Submonoid.one_mem _)
    have ht := norm_sub_le (1 : Matrix (K × I) (K × I) ℂ) (Matrix.kroneckerMap (· * ·) V M)
    linarith
  have heD : ‖D-D₀‖ ≤ (25/9)*δZ := by
    have heq : D-D₀= -Matrix.kroneckerMap (· * ·) (Z-Z₀) M := by
      ext ⟨x,i⟩ ⟨y,j⟩
      simp [D,D₀,Matrix.kroneckerMap_apply,sub_mul]
    rw [heq,norm_neg]
    have hz : 0 ≤ δZ := (norm_nonneg _).trans heZ
    exact (l2_norm_kronecker_le (Z-Z₀) M).trans
      ((mul_le_mul heZ hM (norm_nonneg _) hz).trans_eq (mul_comm _ _))
  have hWh : ‖Wᴴ‖ ≤ 1 := by simpa only [Matrix.l2_opNorm_conjTranspose] using! hW
  have heWh : ‖Wᴴ-W₀ᴴ‖ ≤ δW := by
    simpa only [← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose] using! heW
  have h1 := norm_mul_le_of_le (norm_mul_le_of_le heW (hd Z hZ)) hWh
  have h2 := norm_mul_le_of_le (norm_mul_le_of_le hW₀ heD) hWh
  have h3 := norm_mul_le_of_le (norm_mul_le_of_le hW₀ (hd Z₀ hZ₀)) heWh
  have hsplit : W*D*Wᴴ-W₀*D₀*W₀ᴴ=
      (W-W₀)*D*Wᴴ+W₀*(D-D₀)*Wᴴ+W₀*D₀*(Wᴴ-W₀ᴴ) := by noncomm_ring
  have he : ‖W*D*Wᴴ-W₀*D₀*W₀ᴴ‖ ≤ (25/9)*δZ+(68/9)*δW := by
    rw [hsplit]
    have ha := norm_add_le ((W-W₀)*D*Wᴴ) (W₀*(D-D₀)*Wᴴ)
    have hb := norm_add_le ((W-W₀)*D*Wᴴ+W₀*(D-D₀)*Wᴴ) (W₀*D₀*(Wᴴ-W₀ᴴ))
    linarith
  change ‖T*(W*D*Wᴴ)*T-T*(W₀*D₀*W₀ᴴ)*T‖ ≤ _
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  simpa only [one_mul,mul_one] using! norm_mul_le_of_le (norm_mul_le_of_le hT he) hT

noncomputable def idealFourier (s : ℕ) : Matrix (Reg s × I) (Reg s × I) ℂ :=
  prepareRegister (relabelGate (bitVecEquiv s).symm (QFTMatrix (2^s)))

theorem native_error (s b : ℕ) (M : Matrix I I ℂ) (hM : ‖M‖ ≤ 25/9) :
    let T := DyadicHadamardFactorCandidate.factor s (DyadicPreconditionerWordCandidate.gridZero (I := I) s)
    let W := FramedNumericalFourierCandidate.matrix (I := I) s b
    let W₀ := idealFourier (I := I) s
    let Z := DyadicGridPhaseCandidate.matrix s b
    let Z₀ := DyadicGridPhaseCandidate.ideal s
    ‖T*(W*(1-Matrix.kroneckerMap (· * ·) Z M)*Wᴴ)*T-
      T*(W₀*(1-Matrix.kroneckerMap (· * ·) Z₀ M)*W₀ᴴ)*T‖ ≤
      ((25 : ℝ)*s+68*FramedNumericalFourierCandidate.gateBound s)/(9*(2 : ℝ)^b) := by
  try dsimp only
  have hz := DyadicGridPhaseCandidate.matrix_unitary s b
  have hz₀ : DyadicGridPhaseCandidate.ideal s ∈ Matrix.unitaryGroup _ ℂ := by
    rw [DyadicGridPhaseCandidate.ideal,← DyadicGridPhaseCandidate.positive_matrix]
    exact adjoint_unitary (localDyadicProgram_run_adjoint_cost s (DyadicGridPhaseCandidate.positive s)
      (Qatlib.Foundations.PureStateMath.Ket (ZeroStr s))).2.2.2.2.1
  have hw : FramedNumericalFourierCandidate.matrix (I := I) s b ∈ Matrix.unitaryGroup _ ℂ :=
    prepareRegister_unitary (numericalDyadicProgram_run s b (localQFT s) (Qatlib.Foundations.PureStateMath.Ket (ZeroStr s))).2.2.1
  have hw₀ : idealFourier (I := I) s ∈ Matrix.unitaryGroup _ ℂ := by
    rw [idealFourier,← (localQFT_exact_positive_matrix s).1]
    exact prepareRegister_unitary (localDyadicProgram_run_adjoint_cost s (localQFT s) (Qatlib.Foundations.PureStateMath.Ket (ZeroStr s))).2.2.2.2.1
  have h := error _ _ _ _ _ M (l2_norm_unitary_le_one hz) (l2_norm_unitary_le_one hz₀)
    (l2_norm_unitary_le_one hw) (l2_norm_unitary_le_one hw₀)
    (DyadicHadamardFactorCandidate.factor_contraction s (DyadicPreconditionerWordCandidate.gridZero (I := I) s)) hM _ _
    (DyadicGridPhaseCandidate.matrix_error s b) (FramedNumericalFourierCandidate.matrix_error s b)
  calc
    _ ≤ (25/9)*((s : ℝ)/(2 : ℝ)^b)+(68/9)*
        ((FramedNumericalFourierCandidate.gateBound s : ℝ)/(2 : ℝ)^b) := h
    _ = _ := by ring

#print axioms error
#print axioms native_error
end Qatlib.GridPreconditionerPerturbationCandidate
