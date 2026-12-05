import QatlibOpenQuestions.Concepts.ResolventCompiler.CompiledFourArmShift
import QatlibOpenQuestions.Concepts.ResolventCompiler.FramedFreshKnownFactor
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
/-! OQ source-PR candidate. Public grid spectators and control reindexing
lift the actual controlled-input word. The grid phase acts on the whole
grid register, with exact target I-Z⊗M at scale4 and no free SELECT. -/
set_option autoImplicit false
namespace Qatlib.GridControlledShiftCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open WholeWalkSourceLiftCandidate FramedFreshKnownFactorCandidate

variable {K X H I : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
  [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

noncomputable def controlFrame (L : Matrix X (Bool × H) ℂ) : Matrix (K × X) (Bool × (K × H)) ℂ :=
  parallelFrame K L*coordinateFrame (controlSpectatorEquiv K H)

theorem controlFrame_isometry (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L) :
    IsIsometry (controlFrame (K := K) L) :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (parallelFrame_isometry K L hL) (coordinateFrame_isometry _)

omit [Fintype K] [Fintype H] in
theorem controlled_parallel_relabel (U : Matrix H H ℂ) :
    relabelGate (controlSpectatorEquiv K H) (controlOracle (parallelOracle (J := K) U))=
      parallelOracle (J := K) (controlOracle U) := by
  rw [controlOracle_parallelOracle]
  ext x y
  simp [relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply]

omit [DecidableEq X] in
theorem control_transport (C : Matrix X X ℂ) (U : Matrix H H ℂ)
    (L : Matrix X (Bool × H) ℂ) (he : C*L=L*controlOracle U) :
    parallelOracle (J := K) C*controlFrame (K := K) L=
      controlFrame L*controlOracle (parallelOracle (J := K) U) := by
  have hp := parallelFrame_transport K L C (controlOracle U) he
  have hr := coordinateFrame_action (controlSpectatorEquiv K H) (controlOracle (parallelOracle (J := K) U))
  rw [controlled_parallel_relabel] at hr
  unfold controlFrame
  erw [← Matrix.mul_assoc,hp,Matrix.mul_assoc,hr]
  exact (Matrix.mul_assoc _ _ _).symm

theorem grid_phase_frame (Z : Matrix K K ℂ) (F : Matrix H I ℂ) :
    (parallelFrame K F)ᴴ*prepareRegister (I := H) Z=
      prepareRegister (I := I) Z*(parallelFrame K F)ᴴ := by
  simp only [parallelFrame,prepareRegister,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

noncomputable def program (Z : Matrix K K ℂ) (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (body : List (AdjointStep X)) :=
  CompiledFourArmShiftCandidate.program (prepareRegister (I := H) Z) (controlFrame (K := K) L)
    (controlFrame_isometry L hL) ((parallelWiring K).word body)

theorem grid_shift (Q : Matrix X X ℂ) (hQ : Q ∈ Matrix.unitaryGroup X ℂ)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (he : evaluate Q body*L=L*controlOracle U)
    (Z : Matrix K K ℂ) (hZ : Z ∈ Matrix.unitaryGroup K ℂ)
    (F : Matrix H I ℂ) (hF : IsIsometry F) (M : Matrix I I ℂ)
    (hM : compress F U F=(9/25 : ℝ) • M) :
    let cs := program Z L hL body
    let O := parallelOracle (J := Fin 4) (parallelOracle (J := K) Q)
    let R := CompiledFourArmShiftCandidate.successFrame (controlFrame (K := K) L) (parallelFrame K F)
    WellFormedAdjointCircuit cs ∧
      BlockEncoding (1-Matrix.kroneckerMap (· * ·) Z M) (evaluate O cs) R R 4 0 ∧
      adjointQueryCount cs=adjointQueryCount body ∧ adjointGateCount cs=adjointGateCount body+5 ∧
      evaluate O (adjointCircuit cs)=(evaluate O cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=adjointQueryCount body ∧
      adjointGateCount (adjointCircuit cs)=adjointGateCount body+5 := by
  try dsimp only
  let w := parallelWiring (H := X) K
  have hLk := controlFrame_isometry (K := K) L hL
  have he' : evaluate (w.apply Q) (w.word body)*controlFrame (K := K) L=
      controlFrame L*controlOracle (parallelOracle (J := K) U) := by
    rw [w.word_evaluate]
    exact control_transport _ _ L he
  have hMk : compress (parallelFrame K F) (parallelOracle (J := K) U) (parallelFrame K F)=
      (9/25 : ℝ) • parallelOracle (J := K) M := by
    rw [parallel_compress,hM]
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases hij : i=j <;> simp [parallelOracle,select,Matrix.smul_apply,hij]
  have hx := CompiledFourArmShiftCandidate.compiled_shift (w.apply Q) (w.unitary Q hQ)
    (w.word body) (w.word_wellFormed body hb) _ hLk _ (parallelOracle_unitary hU) he'
    (prepareRegister (I := H) Z) (prepareRegister_unitary hZ) (parallelFrame K F)
    (parallelFrame_isometry K F hF) (prepareRegister (I := I) Z) (parallelOracle (J := K) M)
    (grid_phase_frame Z F) hMk
  try dsimp only at hx
  have hZM : prepareRegister (I := I) Z*parallelOracle (J := K) M=Matrix.kroneckerMap (· * ·) Z M := by
    simp only [prepareRegister,parallelOracle_eq_kronecker,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [hZM] at hx
  have hn := w.word_counts body
  rw [hn.1,hn.2] at hx
  exact hx

#print axioms control_transport
#print axioms grid_shift
end Qatlib.GridControlledShiftCandidate
