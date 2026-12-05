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

/-! OQ local candidate. Fresh known factors around distinct input and
output frames retain the complete source word. Each list entry is a
paid known frame-extension macro; elementary synthesis is separate. -/
set_option autoImplicit false
namespace Qatlib.TwoFrameFreshFactorCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open WholeWalkSourceLiftCandidate FramedKnownConjugationCandidate FramedFreshKnownFactorCandidate

variable {K H I : Type} [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]

omit [DecidableEq H] [Fintype I] [DecidableEq I] in
theorem parallel_compress (L R : Matrix H I ℂ) (U : Matrix H H ℂ) :
    compress (parallelFrame K L) (parallelOracle (J := K) U) (parallelFrame K R)=
      parallelOracle (J := K) (compress L U R) := by
  simp only [compress,parallelFrame,parallelOracle_eq_kronecker,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem right_corner (L R : Matrix H I ℂ) (hR : IsIsometry R) (k : K)
    (U : Matrix H H ℂ) (V : Matrix (K × I) (K × I) ℂ) :
    compress (tagFrame k L) (parallelOracle (J := K) U*frameUnitary (parallelFrame K R) V) (tagFrame k R)=
      compress L U R*compress (encodingFiber k) V (encodingFiber k) := by
  let E := parallelFrame K R
  let f := encodingFiber (I := I) k
  have hE : IsIsometry E := parallelFrame_isometry K R hR
  have ha : frameUnitary E V*tagFrame k R=E*(V*f) := by
    rw [← parallel_fiber R k]
    change frameUnitary E V*(E*f)=_
    rw [← Matrix.mul_assoc,frameUnitary_frame E hE,Matrix.mul_assoc]
  calc
    _ = (tagFrame k L)ᴴ*parallelOracle (J := K) U*(E*(V*f)) := by
      simp only [compress,Matrix.mul_assoc]
      rw [ha]
    _ = fᴴ*compress (parallelFrame K L) (parallelOracle (J := K) U) E*V*f := by
      rw [← parallel_fiber L k]
      dsimp only [E,f]
      erw [Matrix.conjTranspose_mul]
      simp only [compress,Matrix.mul_assoc]
    _ = fᴴ*parallelOracle (J := K) (compress L U R)*V*f := by rw [parallel_compress]
    _ = _ := by
      dsimp only [f]
      erw [fiber_left]
      simp only [compress,Matrix.mul_assoc]
      repeat' erw [Matrix.mul_assoc]

theorem left_corner (L R : Matrix H I ℂ) (hL : IsIsometry L) (k : K)
    (U : Matrix H H ℂ) (V : Matrix (K × I) (K × I) ℂ) :
    compress (tagFrame k L) (frameUnitary (parallelFrame K L) V*parallelOracle (J := K) U) (tagFrame k R)=
      compress (encodingFiber k) V (encodingFiber k)*compress L U R := by
  have h := congrArg Matrix.conjTranspose (right_corner R L hL k Uᴴ Vᴴ)
  simpa only [compress_adjoint,Matrix.conjTranspose_mul,frameUnitary_adjoint,parallelOracle_adjoint,
    Matrix.conjTranspose_conjTranspose] using h

theorem factors_consumer (Q : Matrix H H ℂ) (hQ : Q ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body)
    (L R : Matrix H I ℂ) (hL : IsIsometry L) (hR : IsIsometry R) (k : K)
    (gs : List (Matrix (K × I) (K × I) ℂ)) (hgs : ∀ G ∈ gs, G ∈ Matrix.unitaryGroup (K × I) ℂ) :
    let O := parallelOracle (J := K) Q
    let A := compress L (evaluate Q body) R
    let D := compress (encodingFiber k) gs.prod (encodingFiber k)
    let right := rightProgram R gs body
    let left := leftProgram L gs body
    WellFormedAdjointCircuit right ∧ WellFormedAdjointCircuit left ∧
      ProjectedUnitaryEncoding (A*D) (evaluate O right) (tagFrame k L) (tagFrame k R) ∧
      ProjectedUnitaryEncoding (D*A) (evaluate O left) (tagFrame k L) (tagFrame k R) ∧
      adjointQueryCount right=adjointQueryCount body ∧ adjointQueryCount left=adjointQueryCount body ∧
      adjointGateCount right=adjointGateCount body+gs.length ∧ adjointGateCount left=adjointGateCount body+gs.length := by
  try dsimp only
  let w := parallelWiring (H := H) K
  have hEL := parallelFrame_isometry K L hL
  have hER := parallelFrame_isometry K R hR
  have hkl := known_wellFormed _ hEL gs hgs
  have hkr := known_wellFormed _ hER gs hgs
  have hw := w.word_wellFormed body hb
  have hright := hw.append hkr
  have hleft := hkl.append hw
  have hl := tagFrame_isIsometry k L hL
  have hr := tagFrame_isIsometry k R hR
  have heR : evaluate (parallelOracle (J := K) Q) (rightProgram R gs body)=
      parallelOracle (J := K) (evaluate Q body)*frameUnitary (parallelFrame K R) gs.prod := by
    rw [rightProgram,evaluate_append,known_evaluate _ _ hER]
    exact congrArg (fun U => U*frameUnitary (parallelFrame K R) gs.prod) (w.word_evaluate Q body)
  have heL : evaluate (parallelOracle (J := K) Q) (leftProgram L gs body)=
      frameUnitary (parallelFrame K L) gs.prod*parallelOracle (J := K) (evaluate Q body) := by
    rw [leftProgram,evaluate_append,known_evaluate _ _ hEL]
    exact congrArg (fun U => frameUnitary (parallelFrame K L) gs.prod*U) (w.word_evaluate Q body)
  have hnl := known_counts (parallelFrame K L) gs
  have hnr := known_counts (parallelFrame K R) gs
  have hbcount := w.word_counts body
  refine ⟨hright,hleft,⟨hright.evaluate_unitary (parallelOracle_unitary hQ),hl,hr,?_⟩,
    ⟨hleft.evaluate_unitary (parallelOracle_unitary hQ),hl,hr,?_⟩,?_,?_,?_,?_⟩
  · rw [heR,right_corner L R hR]
  · rw [heL,left_corner L R hL]
  · simp only [rightProgram,adjointQueryCount_append,hnr.1,add_zero]; exact hbcount.1
  · simp only [leftProgram,adjointQueryCount_append,hnl.1,zero_add]; exact hbcount.1
  · simp only [rightProgram,adjointGateCount_append,hnr.2]; exact congrArg (fun n => n+gs.length) hbcount.2
  · simp only [leftProgram,adjointGateCount_append,hnl.2]; rw [hbcount.2]; omega

#print axioms right_corner
#print axioms left_corner
#print axioms factors_consumer
end Qatlib.TwoFrameFreshFactorCandidate
