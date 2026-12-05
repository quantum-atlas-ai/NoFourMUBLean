import QatlibOpenQuestions.Concepts.ResolventCompiler.SpectatorQueryLayout
import QatlibOpenQuestions.Concepts.ResolventCompiler.ActualSkewPinch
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
set_option maxHeartbeats 1000000
namespace Qatlib.GuardedSourceCompilerCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open SpectatorQueryLayoutCandidate ActualSkewPinchCandidate ControlledSourceLoweringCandidate

variable {H G S I : Type} [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]
  [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def skewFrame (e : S × (Bool × H) ≃ G) (F : Matrix G I ℂ) :
    Matrix (Extended (S × H)) I ℂ := loweredFrame e*tagFrame false F

noncomputable def guardedWord (e : S × (Bool × H) ≃ G)
    (body : List (AdjointStep G)) (F : Matrix G I ℂ) (Z : Matrix I I ℂ) :
    List (AdjointStep (Bool × Extended (S × H))) :=
  pinchWord (frameUnitary (skewFrame e F) Z) (loweredWord e (skewWord body))

noncomputable def guardedQuery (C : Matrix (Bool × H) (Bool × H) ℂ) :
    Matrix (Bool × Extended (S × H)) (Bool × Extended (S × H)) ℂ :=
  parallelOracle (J := Bool) (loweredQuery (S := S) C)

noncomputable def guardedFrame (e : S × (Bool × H) ≃ G) (F : Matrix G I ℂ) :
    Matrix (Bool × Extended (S × H)) I ℂ := tagFrame false (skewFrame e F)

omit [Fintype I] [DecidableEq I] in
theorem compress_intertwining {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (L : Matrix X Y ℂ) (hL : IsIsometry L) (F : Matrix Y I ℂ)
    (U : Matrix X X ℂ) (V : Matrix Y Y ℂ) (he : U*L=L*V) :
    compress (L*F) U (L*F)=compress F V F := by
  have hh : Lᴴ*L=1 := hL
  simp only [compress,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U L F,he,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Lᴴ L,hh,Matrix.one_mul]

theorem guarded_consumer (e : S × (Bool × H) ≃ G)
    (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep G)) (hb : WellFormedAdjointCircuit body)
    (F : Matrix G I ℂ) (hF : IsIsometry F)
    (Z : Matrix I I ℂ) (hZ : Z ∈ Matrix.unitaryGroup I ℂ) (hZa : Zᴴ=Z)
    (A : Matrix I I ℂ) (hA : Aᴴ= -A) (hAZ : Zᴴ*A*Z=A)
    (η : ℝ) (he : ‖compress F (evaluate ((layout e).apply (controlOracle O)) body) F-A‖ ≤ η) :
    let C := compress F (evaluate ((layout e).apply (controlOracle O)) body) F
    let N := pinch Z (skewPart C)
    let word := guardedWord e body F Z
    let Q := guardedQuery (S := S) (controlOracle O)
    let R := guardedFrame e F
    WellFormedAdjointCircuit word ∧ ProjectedUnitaryEncoding N (evaluate Q word) R R ∧
      Nᴴ= -N ∧ Z*N=N*Z ∧ ‖N-A‖ ≤ η ∧ ‖N‖ ≤ 1 ∧
      adjointQueryCount word=2*adjointQueryCount body ∧
      adjointGateCount word=2*adjointGateCount body+4*adjointQueryCount body+9 := by
  try dsimp only
  let sw := skewWord body
  let Q₀ := (layout e).apply (controlOracle O)
  have hsw := skewWord_wellFormed body hb
  have hl := loweredWord_semantics e sw hsw O hO
  have hFs : IsIsometry (skewFrame e F) :=
    Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hl.2.1 (tagFrame_isIsometry _ _ hF)
  have hQ : loweredQuery (S := S) (controlOracle O) ∈ Matrix.unitaryGroup (Extended (S × H)) ℂ := by
    rw [loweredQuery_eq]
    exact suppliedQuery_unitary _ (controlOracle_unitary (parallelOracle_unitary hO))
  have hcorner : compress (skewFrame e F)
      (evaluate (loweredQuery (S := S) (controlOracle O)) (loweredWord e sw)) (skewFrame e F)=
      skewPart (compress F (evaluate Q₀ body) F) := by
    exact (compress_intertwining (loweredFrame e) hl.2.1 (tagFrame false F) _ _ hl.2.2.1).trans
      (skewWord_compress Q₀ body F)
  have hp := actual_pinched_block (loweredQuery (S := S) (controlOracle O)) hQ
    (loweredWord e sw) hl.1 (skewFrame e F) hFs Z hZ
  rw [hcorner] at hp
  have hw : WellFormedAdjointCircuit (guardedWord e body F Z) :=
    pinchWord_wellFormed _ (frameUnitary_unitary _ hFs Z hZ) _ hl.1
  have hZZ : Z*Z=1 := by
    have hh : Zᴴ*Z=1 := Matrix.mem_unitaryGroup_iff'.mp hZ
    rwa [hZa] at hh
  have hs := skewWord_counts body
  have hn := pinchWord_counts (frameUnitary (skewFrame e F) Z) (loweredWord e sw)
  have hq : adjointQueryCount (guardedWord e body F Z)=2*adjointQueryCount body :=
    hn.1.trans (hl.2.2.2.1.trans hs.1)
  have hg : adjointGateCount (guardedWord e body F Z)=
      2*adjointGateCount body+4*adjointQueryCount body+9 := by
    calc
      _ = adjointGateCount (loweredWord e sw)+4 := hn.2
      _ = adjointGateCount sw+2*adjointQueryCount sw+4 := by rw [hl.2.2.2.2]
      _ = _ := by
        rw [show adjointGateCount sw=2*adjointGateCount body+5 from hs.2,
          show adjointQueryCount sw=2*adjointQueryCount body from hs.1]
        omega
  refine ⟨hw,hp,pinch_skew Z _ (skewPart_skew _),pinch_commute Z _ hZa hZZ,
    (pinch_error Z _ A hZ hAZ).trans ((skewPart_error _ A hA).trans he),?_,hq,hg⟩
  rw [← hp.encoded]
  exact l2_norm_compress_le_one hp.left_isometry hp.unitary hp.right_isometry

#print axioms guarded_consumer
end Qatlib.GuardedSourceCompilerCandidate
