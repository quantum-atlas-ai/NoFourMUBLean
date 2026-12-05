import QatlibOpenQuestions.Concepts.ResolventCompiler.ActualSymmetrization
import QatlibOpenQuestions.Concepts.ResolventCompiler.WiredAdjointWord
import Qatlib.Concepts.AmplitudeCore.InvFreePhase.SubspaceUnitary
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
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
OQ source-PR candidate: actual matrix-macro words retain the original supplied
controlled-source interface and all work. Public frame/guard production,
known-gate synthesis and later CARE consumers are separate obligations.
-/
set_option autoImplicit false
namespace Qatlib.ActualSkewPinchCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral CompletedSignalCandidate WiredAdjointWordCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def skewPart (A : Matrix I I ℂ) : Matrix I I ℂ := (1/2 : ℝ) • (A-Aᴴ)
noncomputable def pinch (Z A : Matrix I I ℂ) : Matrix I I ℂ := (1/2 : ℝ) • (A+Zᴴ*A*Z)

omit [Fintype I] [DecidableEq I] in
theorem skewPart_skew (A : Matrix I I ℂ) : (skewPart A)ᴴ= -skewPart A := by
  simp only [skewPart,Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose]
  module

theorem skewPart_error (A B : Matrix I I ℂ) (hB : Bᴴ= -B) :
    ‖skewPart A-B‖ ≤ ‖A-B‖ := by
  have hid : skewPart A-B=(1/2 : ℝ) • ((A-B)-(A-B)ᴴ) := by
    simp only [skewPart,Matrix.conjTranspose_sub,hB]
    module
  rw [hid,norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<1/2)]
  calc
    _ ≤ (1/2 : ℝ)*(‖A-B‖+‖(A-B)ᴴ‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ = _ := by rw [Matrix.l2_opNorm_conjTranspose]; ring

omit [DecidableEq I] in
theorem pinch_skew (Z A : Matrix I I ℂ) (hA : Aᴴ= -A) : (pinch Z A)ᴴ= -pinch Z A := by
  simp only [pinch,Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hA,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.mul_assoc]
  module

theorem pinch_error (Z A B : Matrix I I ℂ) (hZ : Z ∈ Matrix.unitaryGroup I ℂ)
    (hB : Zᴴ*B*Z=B) : ‖pinch Z A-B‖ ≤ ‖A-B‖ := by
  have hid : pinch Z A-B=(1/2 : ℝ) • ((A-B)+Zᴴ*(A-B)*Z) := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,hB,pinch]
    module
  have hz : ‖Zᴴ*(A-B)*Z‖ ≤ ‖A-B‖ := by
    calc
      _ ≤ ‖Zᴴ‖*‖A-B‖*‖Z‖ := (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1*‖A-B‖*1 := mul_le_mul
        (mul_le_mul_of_nonneg_right (l2_norm_unitary_le_one (adjoint_unitary hZ)) (norm_nonneg _))
        (l2_norm_unitary_le_one hZ) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [hid,norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<1/2)]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans (by linarith only [hz])

theorem pinch_commute (Z A : Matrix I I ℂ) (hZ : Zᴴ=Z) (hZZ : Z*Z=1) :
    Z*pinch Z A=pinch Z A*Z := by
  simp only [pinch,hZ,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
  congr 1
  have hl : Z*(Z*A*Z)=A*Z := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hZZ,Matrix.one_mul]
  have hr : (Z*A*Z)*Z=Z*A := by rw [Matrix.mul_assoc (Z*A) Z Z,hZZ,Matrix.mul_one]
  rw [hl,hr,add_comm]

noncomputable def negAdjWord (body : List (AdjointStep H)) : List (AdjointStep H) :=
  .gate (-1) :: adjointCircuit body

theorem negAdjWord_wellFormed (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body) :
    WellFormedAdjointCircuit (negAdjWord body) := by
  have hn : (-1 : Matrix H H ℂ) ∈ Matrix.unitaryGroup H ℂ := by
    rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
    simp
  exact (WellFormedAdjointCircuit.gate_cons_iff _ _).mpr ⟨hn,hb.adjointCircuit⟩

noncomputable def skewWord (body : List (AdjointStep H)) : List (AdjointStep (Bool × H)) :=
  [.gate (prepareRegister (I := H) labelPrepare)ᴴ] ++
    compileSelected body (negAdjWord body) ++ [.gate (prepareRegister (I := H) labelPrepare)]

theorem skewWord_evaluate (O : Matrix H H ℂ) (body : List (AdjointStep H)) :
    evaluate (controlOracle O) (skewWord body)=
      (prepareRegister (I := H) labelPrepare)ᴴ*
        averageCircuit (evaluate O body) (-(evaluate O body)ᴴ)*prepareRegister labelPrepare := by
  simp only [skewWord,negAdjWord,evaluate_append,evaluate,instructionMatrix,Matrix.mul_one,
    evaluate_compileSelected,evaluate_adjointCircuit,Matrix.neg_mul,Matrix.one_mul,averageCircuit]

theorem skewWord_wellFormed (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body) :
    WellFormedAdjointCircuit (skewWord body) := by
  have hp := prepareRegister_unitary (I := H) labelPrepare_unitary
  have hl : WellFormedAdjointCircuit
      ([.gate (prepareRegister (I := H) labelPrepare)ᴴ] : List (AdjointStep (Bool × H))) := by
    simpa using adjoint_unitary hp
  have hr : WellFormedAdjointCircuit
      ([.gate (prepareRegister (I := H) labelPrepare)] : List (AdjointStep (Bool × H))) := by
    simpa using hp
  exact (hl.append (compileSelected_wellFormed hb (negAdjWord_wellFormed body hb))).append hr

omit [Fintype H] in
theorem skewWord_counts (body : List (AdjointStep H)) :
    adjointQueryCount (skewWord body)=2*adjointQueryCount body ∧
      adjointGateCount (skewWord body)=2*adjointGateCount body+5 := by
  simp [skewWord,negAdjWord,queryCount_compileSelected,gateCount_compileSelected,
    adjointQueryCount,adjointGateCount]
  omega

theorem skewWord_compress (O : Matrix H H ℂ) (body : List (AdjointStep H)) (F : Matrix H I ℂ) :
    compress (tagFrame false F) (evaluate (controlOracle O) (skewWord body)) (tagFrame false F)=
      skewPart (compress F (evaluate O body) F) := by
  rw [skewWord_evaluate]
  have he (M : Matrix (Bool × H) (Bool × H) ℂ) :
      compress (tagFrame false F)
        ((prepareRegister (I := H) labelPrepare)ᴴ*M*prepareRegister labelPrepare) (tagFrame false F)=
        compress (averageFrame F) M (averageFrame F) := by
    calc
      _ = compress (prepareRegister labelPrepare*tagFrame false F) M
          (prepareRegister labelPrepare*tagFrame false F) := by
        simp only [compress]
        erw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
        rfl
      _ = _ := by erw [label_prepare_frame]
  rw [he,averageCircuit_compress]
  have hneg : compress F (-(evaluate O body)ᴴ) F= -(compress F (evaluate O body) F)ᴴ := by
    rw [compress_adjoint]
    simp [compress]
  rw [hneg]
  ext i j
  norm_num [skewPart,Matrix.smul_apply,Complex.real_smul,sub_eq_add_neg]
  ring

noncomputable def pinchWord (G : Matrix H H ℂ) (body : List (AdjointStep H)) :
    List (AdjointStep (Bool × H)) :=
  [.gate (prepareRegister (I := H) labelPrepare)ᴴ,.gate (controlOracle G)ᴴ] ++
    (parallelWiring Bool).word body ++
    [.gate (controlOracle G),.gate (prepareRegister (I := H) labelPrepare)]

theorem pinchWord_evaluate (O G : Matrix H H ℂ) (body : List (AdjointStep H)) :
    evaluate (parallelOracle (J := Bool) O) (pinchWord G body)=
      (prepareRegister (I := H) labelPrepare)ᴴ*
        averageCircuit (Gᴴ*evaluate O body*G) (evaluate O body)*prepareRegister labelPrepare := by
  have hs : (controlOracle G)ᴴ*parallelOracle (J := Bool) (evaluate O body)*controlOracle G=
      averageCircuit (Gᴴ*evaluate O body*G) (evaluate O body) := by
    rw [controlOracle_adjoint]
    simp only [controlOracle,parallelOracle,parallel_select_mul,averageCircuit]
    congr 1
    funext b
    cases b <;> simp
  simp only [pinchWord,evaluate_append,evaluate,instructionMatrix,Matrix.mul_one]
  have hw := (parallelWiring Bool).word_evaluate O body
  change evaluate (parallelOracle (J := Bool) O) ((parallelWiring Bool).word body)=
    parallelOracle (J := Bool) (evaluate O body) at hw
  rw [hw]
  have hh := congrArg
    (fun M : Matrix (Bool × H) (Bool × H) ℂ =>
      (prepareRegister (I := H) labelPrepare)ᴴ*M*prepareRegister (I := H) labelPrepare) hs
  try dsimp only at hh
  simpa only [Matrix.mul_assoc] using hh

theorem pinchWord_counts (G : Matrix H H ℂ) (body : List (AdjointStep H)) :
    adjointQueryCount (pinchWord G body)=adjointQueryCount body ∧
      adjointGateCount (pinchWord G body)=adjointGateCount body+4 := by
  have h := (parallelWiring Bool).word_counts body
  simp [pinchWord,adjointQueryCount,adjointGateCount,h.1,h.2]

theorem pinchWord_wellFormed (G : Matrix H H ℂ) (hG : G ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body) :
    WellFormedAdjointCircuit (pinchWord G body) := by
  have hp := prepareRegister_unitary (I := H) labelPrepare_unitary
  have hc := controlOracle_unitary hG
  have hl : WellFormedAdjointCircuit
      ([.gate (prepareRegister (I := H) labelPrepare)ᴴ,.gate (controlOracle G)ᴴ] :
        List (AdjointStep (Bool × H))) := by
    simp [adjoint_unitary hp,adjoint_unitary hc]
  have hr : WellFormedAdjointCircuit
      ([.gate (controlOracle G),.gate (prepareRegister (I := H) labelPrepare)] :
        List (AdjointStep (Bool × H))) := by
    simp [hp,hc]
  exact (hl.append ((parallelWiring Bool).word_wellFormed body hb)).append hr

theorem pinchWord_compress (O G : Matrix H H ℂ) (body : List (AdjointStep H))
    (F : Matrix H I ℂ) (Z : Matrix I I ℂ) (hGF : G*F=F*Z) :
    compress (tagFrame false F) (evaluate (parallelOracle (J := Bool) O) (pinchWord G body))
      (tagFrame false F)=pinch Z (compress F (evaluate O body) F) := by
  rw [pinchWord_evaluate]
  have he (M : Matrix (Bool × H) (Bool × H) ℂ) :
      compress (tagFrame false F)
        ((prepareRegister (I := H) labelPrepare)ᴴ*M*prepareRegister labelPrepare) (tagFrame false F)=
        compress (averageFrame F) M (averageFrame F) := by
    calc
      _ = compress (prepareRegister labelPrepare*tagFrame false F) M
          (prepareRegister labelPrepare*tagFrame false F) := by
        simp only [compress]
        erw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
        rfl
      _ = _ := by erw [label_prepare_frame]
  rw [he,averageCircuit_compress]
  have hc : compress F (Gᴴ*evaluate O body*G) F=Zᴴ*compress F (evaluate O body) F*Z := by
    have hleft : Fᴴ*Gᴴ=Zᴴ*Fᴴ := by
      simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hGF
    simp only [compress,Matrix.mul_assoc]
    rw [hGF,← Matrix.mul_assoc Fᴴ Gᴴ,hleft]
    simp only [Matrix.mul_assoc]
  rw [hc]
  ext i j
  norm_num [pinch,Matrix.smul_apply,Complex.real_smul]
  ring

/-- A fully specified known extension, identity off the known input frame.
Its production/control/synthesis cost is separate from the source query fee. -/
theorem actual_pinched_block (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body)
    (F : Matrix H I ℂ) (hF : IsIsometry F) (Z : Matrix I I ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup I ℂ) :
    ProjectedUnitaryEncoding (pinch Z (compress F (evaluate O body) F))
      (evaluate (parallelOracle (J := Bool) O) (pinchWord (frameUnitary F Z) body))
      (tagFrame false F) (tagFrame false F) := by
  refine ⟨(pinchWord_wellFormed _ (frameUnitary_unitary F hF Z hZ) body hb).evaluate_unitary
    (parallelOracle_unitary hO),tagFrame_isIsometry _ _ hF,tagFrame_isIsometry _ _ hF,?_⟩
  exact pinchWord_compress O _ body F Z (frameUnitary_frame F hF Z)

#print axioms skewWord_compress
#print axioms pinchWord_evaluate
#print axioms actual_pinched_block
end Qatlib.ActualSkewPinchCandidate
