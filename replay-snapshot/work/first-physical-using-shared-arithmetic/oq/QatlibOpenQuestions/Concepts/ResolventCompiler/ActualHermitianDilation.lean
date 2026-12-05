import QatlibOpenQuestions.Concepts.ResolventCompiler.ControlledPublicSourceWord
import QatlibOpenQuestions.Concepts.ResolventCompiler.GuardedSourceCompiler
import QatlibOpenQuestions.Concepts.ResolventCompiler.ChebyshevWalk
import Qatlib.Concepts.CoherentSim.CoherentOAA.OperatorResponse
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
OQ source-PR candidate. Conjugating a public full Hermitian flip by the
actual compiled controlled word makes the complete dirty-space extension
Hermitian, rather than assuming this from its initialized-space target.
-/
set_option autoImplicit false
namespace Qatlib.ActualHermitianDilationCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open ControlledPublicSourceWordCandidate ChebyshevWalkCandidate

variable {X H I : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]

noncomputable def flip : Matrix (Bool × H) (Bool × H) ℂ := TensorGate PauliX 1

theorem flip_unitary : flip (H := H) ∈ Matrix.unitaryGroup _ ℂ :=
  tensorGate_unitary pauliX_unitary (Submonoid.one_mem _)

omit [Fintype H] in
theorem flip_adjoint : (flip (H := H))ᴴ=flip := by
  ext ⟨b,i⟩ ⟨d,j⟩
  cases b <;> cases d <;>
    simp [flip,Matrix.conjTranspose_apply,tensorGate_apply,PauliX,permMatrix,Matrix.one_apply,eq_comm]

noncomputable def ideal (U : Matrix H H ℂ) : Matrix (Bool × H) (Bool × H) ℂ :=
  (controlOracle U)ᴴ*flip*controlOracle U

theorem ideal_apply (U : Matrix H H ℂ) (b d : Bool) (i j : H) :
    ideal U (b,i) (d,j)=if b=d then 0 else if b then Uᴴ i j else U i j := by
  cases b <;> cases d <;>
    simp [ideal,controlOracle,select,flip,tensorGate_apply,PauliX,permMatrix,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Matrix.one_apply]

def doubledFrame (F : Matrix H I ℂ) : Matrix (Bool × H) (I ⊕ I) ℂ :=
  Matrix.fromCols (tagFrame false F) (tagFrame true F)

theorem doubledFrame_isometry (F : Matrix H I ℂ) (hF : IsIsometry F) : IsIsometry (doubledFrame F) := by
  have hfalse : (tagFrame false F)ᴴ*tagFrame false F=1 := tagFrame_isIsometry false F hF
  have htrue : (tagFrame true F)ᴴ*tagFrame true F=1 := tagFrame_isIsometry true F hF
  have hc : (tagFrame false F)ᴴ*tagFrame true F=0 := by
    ext i j
    simp [tagFrame,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
  have hc' : (tagFrame true F)ᴴ*tagFrame false F=0 := by
    have h := congrArg Matrix.conjTranspose hc
    simpa using h
  unfold IsIsometry doubledFrame
  have ha : (Matrix.fromCols (tagFrame false F) (tagFrame true F))ᴴ=
      Matrix.fromRows (tagFrame false F)ᴴ (tagFrame true F)ᴴ := by
    ext i j
    cases i <;> rfl
  rw [ha,Matrix.fromRows_mul_fromCols,hfalse,htrue,hc,hc']
  simp

omit [Fintype I] [DecidableEq I] in
theorem ideal_corner (U : Matrix H H ℂ) (F : Matrix H I ℂ) :
    compress (doubledFrame F) (ideal U) (doubledFrame F)=hermitianDilation (compress F U F) := by
  ext i j
  cases i <;> cases j <;>
    simp [compress,doubledFrame,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,Matrix.fromCols,tagFrame,ideal_apply,hermitianDilation,
      Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

noncomputable def program (L : Matrix X (Bool × H) ℂ) (body : List (AdjointStep X)) :
    List (AdjointStep X) := adjointCircuit body ++ [.gate (frameUnitary L flip)] ++ body

theorem program_evaluate (Q : Matrix X X ℂ) (L : Matrix X (Bool × H) ℂ)
    (body : List (AdjointStep X)) :
    evaluate Q (program L body)=(evaluate Q body)ᴴ*frameUnitary L flip*evaluate Q body := by
  simp [program,evaluate_append,evaluate_adjointCircuit,evaluate,instructionMatrix,Matrix.mul_assoc]

theorem program_adjoint (Q : Matrix X X ℂ) (L : Matrix X (Bool × H) ℂ)
    (body : List (AdjointStep X)) : (evaluate Q (program L body))ᴴ=evaluate Q (program L body) := by
  rw [program_evaluate]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,frameUnitary_adjoint,flip_adjoint,
    Matrix.mul_assoc]

theorem program_wellFormed (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body) :
    WellFormedAdjointCircuit (program L body) := by
  have hg : WellFormedAdjointCircuit ([.gate (frameUnitary L flip)] : List (AdjointStep X)) := by
    simpa using frameUnitary_unitary L hL _ (flip_unitary (H := H))
  exact ((WellFormedAdjointCircuit.adjointCircuit hb).append hg).append hb

omit [Fintype X] in
theorem program_counts (L : Matrix X (Bool × H) ℂ) (body : List (AdjointStep X)) :
    adjointQueryCount (program L body)=2*adjointQueryCount body ∧
      adjointGateCount (program L body)=2*adjointGateCount body+1 := by
  simp [program,adjointQueryCount,adjointGateCount]
  omega

theorem program_frame (Q : Matrix X X ℂ) (hQ : Q ∈ Matrix.unitaryGroup X ℂ)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (he : evaluate Q body*L=L*controlOracle U) :
    evaluate Q (program L body)*L=L*ideal U := by
  have ha := adjoint_intertwining _ _ _ (hb.evaluate_unitary hQ) (controlOracle_unitary hU) he
  calc
    _ = (evaluate Q body)ᴴ*(frameUnitary L flip*(evaluate Q body*L)) := by
      rw [program_evaluate]
      simp only [Matrix.mul_assoc]
    _ = (evaluate Q body)ᴴ*(L*(flip*controlOracle U)) := by
      rw [he,← Matrix.mul_assoc (frameUnitary L flip),frameUnitary_frame L hL,Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc,ha]; simp only [ideal,Matrix.mul_assoc]

theorem actual_dilation (Q : Matrix X X ℂ) (hQ : Q ∈ Matrix.unitaryGroup X ℂ)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (he : evaluate Q body*L=L*controlOracle U) (F : Matrix H I ℂ) (hF : IsIsometry F) :
    let cs := program L body
    let R := L*doubledFrame F
    WellFormedAdjointCircuit cs ∧
      ProjectedUnitaryEncoding (hermitianDilation (compress F U F)) (evaluate Q cs) R R ∧
      (evaluate Q cs)ᴴ=evaluate Q cs ∧
      adjointQueryCount cs=2*adjointQueryCount body ∧
      adjointGateCount cs=2*adjointGateCount body+1 := by
  have hw := program_wellFormed L hL body hb
  have hr := Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hL (doubledFrame_isometry F hF)
  refine ⟨hw,⟨hw.evaluate_unitary hQ,hr,hr,?_⟩,program_adjoint Q L body,program_counts L body⟩
  rw [GuardedSourceCompilerCandidate.compress_intertwining L hL (doubledFrame F) _ _
    (program_frame Q hQ body hb L hL U hU he),ideal_corner]

#print axioms actual_dilation
#print axioms program_adjoint
end Qatlib.ActualHermitianDilationCandidate
