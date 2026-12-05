import QatlibOpenQuestions.Concepts.ResolventCompiler.FramedKnownConjugation
import QatlibOpenQuestions.Concepts.ResolventCompiler.WholeWalkSourceLift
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
/-! OQ source-PR candidate. A paid known gate list uses its own fresh
success register around an arbitrary public frame. The unknown source
work is retained, and the known list acts as identity outside that frame.
Calling this construction twice allocates independent factor registers. -/
set_option autoImplicit false
namespace Qatlib.FramedFreshKnownFactorCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open WholeWalkSourceLiftCandidate FramedKnownConjugationCandidate

variable {K H I : Type} [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]

omit [Fintype H] [DecidableEq H] in
theorem parallel_fiber (F : Matrix H I ℂ) (k : K) :
    parallelFrame K F*encodingFiber k=tagFrame k F := by
  ext ⟨l,h⟩ i
  change (∑ x : K × I, (parallelFrame K F) (l,h) x*encodingFiber k x i)=tagFrame k F (l,h) i
  simp [parallelFrame,Matrix.kroneckerMap_apply,Fintype.sum_prod_type,encodingFiber,tagFrame,Matrix.one_apply,ite_and]

omit [DecidableEq H] [Fintype I] [DecidableEq I] in
theorem parallel_compress (F : Matrix H I ℂ) (U : Matrix H H ℂ) :
    compress (parallelFrame K F) (parallelOracle (J := K) U) (parallelFrame K F)=
      parallelOracle (J := K) (compress F U F) := by
  simp only [compress,parallelFrame,parallelOracle_eq_kronecker,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem fiber_left (A : Matrix I I ℂ) (k : K) :
    (encodingFiber k)ᴴ*parallelOracle (J := K) A=A*(encodingFiber k)ᴴ := by
  ext i ⟨l,j⟩
  change (∑ x : K × I, (encodingFiber k)ᴴ i x*parallelOracle (J := K) A x (l,j))=
    ∑ z : I, A i z*(encodingFiber k)ᴴ z (l,j)
  by_cases h : k=l <;>
    simp [encodingFiber,Matrix.conjTranspose_apply,parallelOracle,select,Fintype.sum_prod_type,h,eq_comm]

theorem right_corner (F : Matrix H I ℂ) (hF : IsIsometry F) (k : K)
    (U : Matrix H H ℂ) (V : Matrix (K × I) (K × I) ℂ) :
    compress (tagFrame k F) (parallelOracle (J := K) U*frameUnitary (parallelFrame K F) V) (tagFrame k F)=
      compress F U F*compress (encodingFiber k) V (encodingFiber k) := by
  let E := parallelFrame K F
  let f := encodingFiber (I := I) k
  have hE : IsIsometry E := parallelFrame_isometry K F hF
  have ha : frameUnitary E V*tagFrame k F=E*(V*f) := by
    rw [← parallel_fiber F k]
    change frameUnitary E V*(E*f)=_
    rw [← Matrix.mul_assoc,frameUnitary_frame E hE,Matrix.mul_assoc]
  calc
    _ = (tagFrame k F)ᴴ*parallelOracle (J := K) U*(E*(V*f)) := by
      simp only [compress,Matrix.mul_assoc]
      rw [ha]
    _ = fᴴ*compress E (parallelOracle (J := K) U) E*V*f := by
      rw [← parallel_fiber F k]
      dsimp only [E,f]
      erw [Matrix.conjTranspose_mul]
      simp only [compress,Matrix.mul_assoc]
    _ = fᴴ*parallelOracle (J := K) (compress F U F)*V*f := by rw [parallel_compress]
    _ = _ := by
      dsimp only [f]
      erw [fiber_left]
      simp only [compress,Matrix.mul_assoc]
      repeat' erw [Matrix.mul_assoc]

theorem left_corner (F : Matrix H I ℂ) (hF : IsIsometry F) (k : K)
    (U : Matrix H H ℂ) (V : Matrix (K × I) (K × I) ℂ) :
    compress (tagFrame k F) (frameUnitary (parallelFrame K F) V*parallelOracle (J := K) U) (tagFrame k F)=
      compress (encodingFiber k) V (encodingFiber k)*compress F U F := by
  have h := congrArg Matrix.conjTranspose (right_corner F hF k Uᴴ Vᴴ)
  simpa only [compress_adjoint,Matrix.conjTranspose_mul,frameUnitary_adjoint,parallelOracle_adjoint,
    Matrix.conjTranspose_conjTranspose] using h

noncomputable def rightProgram (F : Matrix H I ℂ) (gs : List (Matrix (K × I) (K × I) ℂ))
    (body : List (AdjointStep H)) :=
  (parallelWiring K).word body ++ knownWord (parallelFrame K F) gs

noncomputable def leftProgram (F : Matrix H I ℂ) (gs : List (Matrix (K × I) (K × I) ℂ))
    (body : List (AdjointStep H)) :=
  knownWord (parallelFrame K F) gs ++ (parallelWiring K).word body

theorem factors_consumer (Q : Matrix H H ℂ) (hQ : Q ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body)
    (F : Matrix H I ℂ) (hF : IsIsometry F) (k : K)
    (gs : List (Matrix (K × I) (K × I) ℂ)) (hgs : ∀ G ∈ gs, G ∈ Matrix.unitaryGroup (K × I) ℂ) :
    let O := parallelOracle (J := K) Q
    let R := tagFrame k F
    let A := compress F (evaluate Q body) F
    let D := compress (encodingFiber k) gs.prod (encodingFiber k)
    let right := rightProgram F gs body
    let left := leftProgram F gs body
    WellFormedAdjointCircuit right ∧ WellFormedAdjointCircuit left ∧
      ProjectedUnitaryEncoding (A*D) (evaluate O right) R R ∧
      ProjectedUnitaryEncoding (D*A) (evaluate O left) R R ∧
      adjointQueryCount right=adjointQueryCount body ∧ adjointQueryCount left=adjointQueryCount body ∧
      adjointGateCount right=adjointGateCount body+gs.length ∧ adjointGateCount left=adjointGateCount body+gs.length := by
  try dsimp only
  let w := parallelWiring (H := H) K
  have hE := parallelFrame_isometry K F hF
  have hk := known_wellFormed _ hE gs hgs
  have hw := w.word_wellFormed body hb
  have hright := hw.append hk
  have hleft := hk.append hw
  have hr := tagFrame_isIsometry k F hF
  have heR : evaluate (parallelOracle (J := K) Q) (rightProgram F gs body)=
      parallelOracle (J := K) (evaluate Q body)*frameUnitary (parallelFrame K F) gs.prod := by
    rw [rightProgram,evaluate_append,known_evaluate _ _ hE]
    exact congrArg (fun U => U*frameUnitary (parallelFrame K F) gs.prod) (w.word_evaluate Q body)
  have heL : evaluate (parallelOracle (J := K) Q) (leftProgram F gs body)=
      frameUnitary (parallelFrame K F) gs.prod*parallelOracle (J := K) (evaluate Q body) := by
    rw [leftProgram,evaluate_append,known_evaluate _ _ hE]
    exact congrArg (fun U => frameUnitary (parallelFrame K F) gs.prod*U) (w.word_evaluate Q body)
  have hn := known_counts (parallelFrame K F) gs
  have hbcount := w.word_counts body
  refine ⟨hright,hleft,⟨hright.evaluate_unitary (parallelOracle_unitary hQ),hr,hr,?_⟩,
    ⟨hleft.evaluate_unitary (parallelOracle_unitary hQ),hr,hr,?_⟩,?_,?_,?_,?_⟩
  · rw [heR,right_corner F hF]
  · rw [heL,left_corner F hF]
  · simp only [rightProgram,adjointQueryCount_append,hn.1,add_zero]; exact hbcount.1
  · simp only [leftProgram,adjointQueryCount_append,hn.1,zero_add]; exact hbcount.1
  · simp only [rightProgram,adjointGateCount_append,hn.2]; exact congrArg (fun n => n+gs.length) hbcount.2
  · simp only [leftProgram,adjointGateCount_append,hn.2]; rw [hbcount.2]; omega

#print axioms factors_consumer
end Qatlib.FramedFreshKnownFactorCandidate
