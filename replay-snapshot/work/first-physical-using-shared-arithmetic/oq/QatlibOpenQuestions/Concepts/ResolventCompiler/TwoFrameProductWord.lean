import QatlibOpenQuestions.Concepts.ResolventCompiler.TwoFrameBridge
import QatlibOpenQuestions.Concepts.ResolventCompiler.RectangularReciprocalError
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
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SignalPrimitive.HermitianQSVT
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

/-! OQ source-PR candidate. A full word composes two source bodies
through distinct public middle frames and implements the final minus
sign. Both lifted words keep all old work; the bridge is one known
unitary macro and the minus phase is another. -/
set_option autoImplicit false
namespace Qatlib.TwoFrameProductWordCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate TwoFrameBridgeCandidate

variable {H M : Type} [Fintype H] [DecidableEq H] [Fintype M] [DecidableEq M]
open scoped Matrix.Norms.L2Operator

noncomputable def program (F G : Matrix H M ℂ) (ca cb : List (AdjointStep H)) :=
  ([.gate (-1)] : List (AdjointStep (H ⊕ H))) ++
    doubledWiring.word ca ++ [.gate (bridge F G)] ++ doubledWiring.word cb

omit [DecidableEq M] in
theorem program_evaluate (Q : Matrix H H ℂ) (F G : Matrix H M ℂ)
    (ca cb : List (AdjointStep H)) :
    evaluate (doubledWiring.apply Q) (program F G ca cb)=
      -(doubledWiring.apply (evaluate Q ca)*bridge F G*doubledWiring.apply (evaluate Q cb)) := by
  simp [program,evaluate_append,Wiring.word_evaluate,evaluate,instructionMatrix,Matrix.mul_assoc]

theorem program_wellFormed (F G : Matrix H M ℂ) (hF : IsIsometry F) (hG : IsIsometry G)
    (ca cb : List (AdjointStep H)) (ha : WellFormedAdjointCircuit ca) (hb : WellFormedAdjointCircuit cb) :
    WellFormedAdjointCircuit (program F G ca cb) := by
  have hn : (-1 : Matrix (H ⊕ H) (H ⊕ H) ℂ) ∈ Matrix.unitaryGroup _ ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    simp
  have hp : WellFormedAdjointCircuit ([.gate (-1)] : List (AdjointStep (H ⊕ H))) := by simpa using hn
  have hg : WellFormedAdjointCircuit ([.gate (bridge F G)] : List (AdjointStep (H ⊕ H))) := by
    simpa using bridge_unitary F G hF hG
  exact ((hp.append (doubledWiring.word_wellFormed ca ha)).append hg).append
    (doubledWiring.word_wellFormed cb hb)

omit [DecidableEq M] in
theorem program_counts (F G : Matrix H M ℂ) (ca cb : List (AdjointStep H)) :
    adjointQueryCount (program F G ca cb)=adjointQueryCount ca+adjointQueryCount cb ∧
      adjointGateCount (program F G ca cb)=adjointGateCount ca+adjointGateCount cb+2 := by
  have ha := doubledWiring.word_counts ca
  have hb := doubledWiring.word_counts cb
  simp only [program,adjointQueryCount_append,adjointGateCount_append,
    adjointQueryCount,adjointGateCount,ha.1,ha.2,hb.1,hb.2]
  omega

variable {I O : Type}

theorem compressed_corner (W : Matrix (H ⊕ H) (H ⊕ H) ℂ)
    (L : Matrix H O ℂ) (R : Matrix H I ℂ) :
    compress (dilationRightᴴ*L) W (dilationLeftᴴ*R)=Lᴴ*W.toBlocks₂₁*R := by
  have hc := RectangularReciprocalErrorCandidate.compress_dilation21 W
  calc
    _ = Lᴴ*compress dilationRightᴴ W dilationLeftᴴ*R := by
      unfold compress
      erw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
      rfl
    _ = _ := by rw [hc]

variable [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

theorem negative_product_consumer (Q : Matrix H H ℂ) (hQ : Q ∈ Matrix.unitaryGroup H ℂ)
    (ca cb : List (AdjointStep H)) (ha : WellFormedAdjointCircuit ca) (hb : WellFormedAdjointCircuit cb)
    (L : Matrix H O ℂ) (F G : Matrix H M ℂ) (R : Matrix H I ℂ)
    (hF : IsIsometry F) (hR : IsIsometry R)
    (A : Matrix O M ℂ) (S ε : ℝ) (hA : BlockEncoding A (evaluate Q ca) L G S ε) :
    let B := compress F (evaluate Q cb) R
    let cs := program F G ca cb
    WellFormedAdjointCircuit cs ∧
      BlockEncoding (-(A*B)) (evaluate (doubledWiring.apply Q) cs)
        (dilationRightᴴ*L) (dilationLeftᴴ*R) S ε ∧
      adjointQueryCount cs=adjointQueryCount ca+adjointQueryCount cb ∧
      adjointGateCount cs=adjointGateCount ca+adjointGateCount cb+2 ∧
      evaluate (doubledWiring.apply Q) (adjointCircuit cs)=
        (evaluate (doubledWiring.apply Q) cs)ᴴ := by
  dsimp only
  have hw := program_wellFormed F G hF hA.right_isometry ca cb ha hb
  have hcorner : compress (dilationRightᴴ*L)
      (evaluate (doubledWiring.apply Q) (program F G ca cb)) (dilationLeftᴴ*R)=
      -(compress L (evaluate Q ca) G*compress F (evaluate Q cb) R) := by
    rw [compressed_corner,program_evaluate]
    have hn (W : Matrix (H ⊕ H) (H ⊕ H) ℂ) : (-W).toBlocks₂₁= -W.toBlocks₂₁ := rfl
    rw [hn,bridge_corner]
    simp only [compress,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  have hB : ‖compress F (evaluate Q cb) R‖ ≤ 1 := l2_norm_compress_le_one hF (hb.evaluate_unitary hQ) hR
  refine ⟨hw,⟨hw.evaluate_unitary (doubledWiring.unitary Q hQ),
    Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul dilationRight_adjoint_isIsometry hA.left_isometry,
    Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul dilationLeft_adjoint_isIsometry hR,hA.normalization_pos,hA.error_nonneg,?_⟩,
    (program_counts F G ca cb).1,(program_counts F G ca cb).2,evaluate_adjointCircuit _ _⟩
  rw [hcorner]
  have hid : -(A*compress F (evaluate Q cb) R)-
      S • -(compress L (evaluate Q ca) G*compress F (evaluate Q cb) R)=
      -((A-S • compress L (evaluate Q ca) G)*compress F (evaluate Q cb) R) := by
    rw [Matrix.sub_mul,Matrix.smul_mul,smul_neg]
    abel
  rw [hid,norm_neg]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (by simpa only [mul_one] using mul_le_mul hA.error_le hB (norm_nonneg _) hA.error_nonneg)

#print axioms negative_product_consumer
end Qatlib.TwoFrameProductWordCandidate
