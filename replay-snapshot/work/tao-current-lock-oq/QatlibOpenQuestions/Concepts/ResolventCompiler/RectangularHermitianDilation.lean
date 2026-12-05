import QatlibOpenQuestions.Concepts.ResolventCompiler.ActualHermitianDilation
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

/-! OQ source-PR candidate. The same actual full Hermitian word has a
rectangular corner when the two tagged success frames differ. Orthogonal
tags, rather than an unproved orthogonality of the original frames,
provide the direct sum. No inverse of the singular dilation is assumed. -/
set_option autoImplicit false
namespace Qatlib.RectangularHermitianDilationCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open ControlledPublicSourceWordCandidate ChebyshevWalkCandidate
open ActualHermitianDilationCandidate

variable {X H I O : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def frame (F : Matrix H O ℂ) (G : Matrix H I ℂ) : Matrix (Bool × H) (O ⊕ I) ℂ :=
  Matrix.fromCols (tagFrame false F) (tagFrame true G)

theorem frame_isometry (F : Matrix H O ℂ) (G : Matrix H I ℂ)
    (hF : IsIsometry F) (hG : IsIsometry G) : IsIsometry (frame F G) := by
  have hf : (tagFrame false F)ᴴ*tagFrame false F=1 := tagFrame_isIsometry false F hF
  have hg : (tagFrame true G)ᴴ*tagFrame true G=1 := tagFrame_isIsometry true G hG
  have hc : (tagFrame false F)ᴴ*tagFrame true G=0 := by
    ext i j
    simp [tagFrame,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
  have hc' : (tagFrame true G)ᴴ*tagFrame false F=0 := by
    have h := congrArg Matrix.conjTranspose hc
    simpa using h
  unfold IsIsometry frame
  have ha : (Matrix.fromCols (tagFrame false F) (tagFrame true G))ᴴ=
      Matrix.fromRows (tagFrame false F)ᴴ (tagFrame true G)ᴴ := by
    ext i j
    cases i <;> rfl
  rw [ha,Matrix.fromRows_mul_fromCols,hf,hg,hc,hc']
  simp

omit [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem ideal_corner (U : Matrix H H ℂ) (F : Matrix H O ℂ) (G : Matrix H I ℂ) :
    compress (frame F G) (ideal U) (frame F G)=hermitianDilation (compress F U G) := by
  ext i j
  cases i <;> cases j <;>
    simp [compress,frame,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,Matrix.fromCols,tagFrame,ideal_apply,hermitianDilation,
      Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem actual_dilation (Q : Matrix X X ℂ) (hQ : Q ∈ Matrix.unitaryGroup X ℂ)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (he : evaluate Q body*L=L*controlOracle U)
    (F : Matrix H O ℂ) (G : Matrix H I ℂ) (hF : IsIsometry F) (hG : IsIsometry G) :
    let cs := ActualHermitianDilationCandidate.program L body
    let R := L*frame F G
    WellFormedAdjointCircuit cs ∧
      ProjectedUnitaryEncoding (hermitianDilation (compress F U G)) (evaluate Q cs) R R ∧
      (evaluate Q cs)ᴴ=evaluate Q cs ∧
      adjointQueryCount cs=2*adjointQueryCount body ∧
      adjointGateCount cs=2*adjointGateCount body+1 := by
  have hw := program_wellFormed L hL body hb
  have hr := Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hL (frame_isometry F G hF hG)
  refine ⟨hw,⟨hw.evaluate_unitary hQ,hr,hr,?_⟩,program_adjoint Q L body,program_counts L body⟩
  rw [GuardedSourceCompilerCandidate.compress_intertwining L hL (frame F G) _ _
    (program_frame Q hQ body hb L hL U hU he),ideal_corner]

#print axioms frame_isometry
#print axioms actual_dilation
end Qatlib.RectangularHermitianDilationCandidate
