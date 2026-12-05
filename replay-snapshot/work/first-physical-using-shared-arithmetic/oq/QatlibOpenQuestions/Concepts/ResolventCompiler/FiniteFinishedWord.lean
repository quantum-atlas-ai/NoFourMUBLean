import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteScaleEight
import QatlibOpenQuestions.Concepts.ResolventCompiler.RationalCompletedSignal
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
Generic source-PR candidate. Finite rational vectors are public produced data;
Polynomial and CFC objects remain proof representations. The port consumes a
supplied controlled block source and retains its private work. Expansion to
the original raw controlled source and the full original unit remain separate.
-/
set_option autoImplicit false
namespace Qatlib.FiniteFinishedWordCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral FiniteScaleEightCandidate RationalSqrtTableCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem finite_finished_word (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (R : Matrix H I ℂ) (cs : List (AdjointStep H)) (hcs : WellFormedAdjointCircuit cs)
    (T S : Matrix I I ℂ) (hT : T ∈ Matrix.unitaryGroup I ℂ) (hS : S ∈ Matrix.unitaryGroup I ℂ)
    (G : Matrix (Bool × H) (Bool × H) ℂ) (hG : G ∈ Matrix.unitaryGroup (Bool × H) ℂ)
    (hGS : G*scaleEightFrame R=scaleEightFrame R*S) (e : ℝ)
    (henc : BlockEncoding T (evaluate O cs) R R 8 e) (b k : ℕ) :
    let full := AdjointStep.gate G :: finiteAmplify R cs b k
    let V := TensorGate (1 : Matrix Bool Bool ℂ) O
    let F := scaleEightFrame R
    let error := Real.sqrt (6750*e)+27*(32/2^k+1/(4*2^b))
    WellFormedAdjointCircuit full ∧
      ‖evaluate V full*F-F*(S*T)‖ ≤ error ∧
      ‖evaluate V (adjointCircuit full)*F-F*(Tᴴ*Sᴴ)‖ ≤ error ∧
      adjointQueryCount full=27*adjointQueryCount cs ∧
      adjointGateCount full=27*adjointGateCount cs+80 ∧
      adjointQueryCount (adjointCircuit full)=27*adjointQueryCount cs ∧
      adjointGateCount (adjointCircuit full)=27*adjointGateCount cs+80 := by
  dsimp only
  let V := TensorGate (1 : Matrix Bool Bool ℂ) O
  let F := scaleEightFrame R
  let A := evaluate V (finiteAmplify R cs b k)
  let B := evaluate V (scaleEightAmplifyWord R cs)
  let full := AdjointStep.gate G :: finiteAmplify R cs b k
  let err := Real.sqrt (6750*e)+27*(32/2^k+1/(4*2^b))
  have hF : IsIsometry F := scaleEightFrame_isometry R henc.right_isometry
  have hv := tensorGate_unitary (Submonoid.one_mem (Matrix.unitaryGroup Bool ℂ)) hO
  have hf := finiteAmplify_properties O hO R henc.right_isometry cs hcs b k
  have hex := scale_eight_frame_error O R cs T e hO hcs hT henc
  have hA : ‖A*F-F*T‖ ≤ err := by
    have hid : A*F-F*T=(A-B)*F+(B*F-F*T) := by simp only [Matrix.sub_mul]; abel
    rw [hid]
    have hdiff : ‖(A-B)*F‖ ≤ 27*(32/2^k+1/(4*2^b)) := by
      exact (Matrix.l2_opNorm_mul (A-B) F).trans
        (((mul_le_mul_of_nonneg_left (isometry_norm_le hF) (norm_nonneg _)).trans_eq
          (mul_one _)).trans hf.2.2.2)
    exact (norm_add_le _ _).trans ((add_le_add hdiff hex).trans_eq (add_comm _ _))
  have hw : WellFormedAdjointCircuit full :=
    WellFormedAdjointCircuit.gate_cons_iff _ _ |>.mpr ⟨hG,hf.1⟩
  have he : ‖evaluate V full*F-F*(S*T)‖ ≤ err := by
    have hid : evaluate V full*F-F*(S*T)=G*(A*F-F*T) := by
      change G*A*F-F*(S*T)=G*(A*F-F*T)
      rw [Matrix.mul_sub,← Matrix.mul_assoc G F T,hGS]
      simp only [Matrix.mul_assoc]
      rfl
    rw [hid]
    exact (Matrix.l2_opNorm_mul G _).trans
      (((mul_le_mul_of_nonneg_right (l2_norm_unitary_le_one hG) (norm_nonneg _)).trans_eq
        (one_mul _)).trans hA)
  have hi := InitializedAdjointCandidate.adjoint_frame_error (evaluate V full) (S*T) F
    (hw.evaluate_unitary hv) ((Matrix.unitaryGroup I ℂ).mul_mem hS hT) err he
  rw [← evaluate_adjointCircuit,Matrix.conjTranspose_mul] at hi
  have hq : adjointQueryCount full=27*adjointQueryCount cs := by
    simpa only [full,adjointQueryCount] using hf.2.1
  have hg : adjointGateCount full=27*adjointGateCount cs+80 := by
    change adjointGateCount (finiteAmplify R cs b k)+1=27*adjointGateCount cs+80
    rw [hf.2.2.1]
  exact ⟨hw,he,hi,hq,hg,by simpa using hq,by simpa using hg⟩

#print axioms finite_finished_word
end Qatlib.FiniteFinishedWordCandidate
