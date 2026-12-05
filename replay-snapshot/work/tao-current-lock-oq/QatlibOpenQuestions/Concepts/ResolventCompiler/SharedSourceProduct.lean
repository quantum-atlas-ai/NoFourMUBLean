import QatlibOpenQuestions.Concepts.ResolventCompiler.SharedSourceEncoding
import QatlibOpenQuestions.Concepts.ResolventCompiler.TwoFrameProductWord
import QatlibOpenQuestions.Concepts.ResolventCompiler.DoubledSourceLayout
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

/-! OQ source-PR candidate. Two differently laid out source words are
lifted onto independent spectator registers, then composed through the
explicit two-frame bridge. Their queries address one shared source
register; no oracle-dependent matrix is installed as a known gate. -/
set_option autoImplicit false
namespace Qatlib.SharedSourceProductCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate SpectatorQueryLayoutCandidate
open SharedSourceLayoutCandidate SharedSourceEncodingCandidate

variable {H S T G K I M O : Type} [Fintype H] [DecidableEq H]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
open scoped Matrix.Norms.L2Operator

noncomputable def program (e : S × H ≃ G) (f : T × H ≃ K) (s : S) (t : T)
    (F : Matrix K M ℂ) (B : Matrix G M ℂ)
    (ca : List (AdjointStep G)) (cb : List (AdjointStep K)) :=
  TwoFrameProductWordCandidate.program (seedFrame (rightEquiv f) s*F) (seedFrame (leftEquiv e) t*B)
    ((layout (leftEquiv e)).word ca) ((layout (rightEquiv f)).word cb)

theorem negative_product (e : S × H ≃ G) (f : T × H ≃ K) (s : S) (t : T)
    (Q : Matrix H H ℂ) (hQ : Q ∈ Matrix.unitaryGroup H ℂ)
    (ca : List (AdjointStep G)) (cb : List (AdjointStep K))
    (ha : WellFormedAdjointCircuit ca) (hb : WellFormedAdjointCircuit cb)
    (L : Matrix G O ℂ) (B : Matrix G M ℂ) (F : Matrix K M ℂ) (R : Matrix K I ℂ)
    (hF : IsIsometry F) (hR : IsIsometry R)
    (A : Matrix O M ℂ) (α ε : ℝ)
    (hA : BlockEncoding A (evaluate ((layout e).apply Q) ca) L B α ε) :
    let cs := program e f s t F B ca cb
    let Q' := TwoFrameBridgeCandidate.doubledWiring.apply (parallelOracle (J := S × T) Q)
    let L' := dilationRightᴴ*(seedFrame (leftEquiv e) t*L)
    let R' := dilationLeftᴴ*(seedFrame (rightEquiv f) s*R)
    WellFormedAdjointCircuit cs ∧
      BlockEncoding (-(A*compress F (evaluate ((layout f).apply Q) cb) R))
        (evaluate Q' cs) L' R' α ε ∧
      adjointQueryCount cs=adjointQueryCount ca+adjointQueryCount cb ∧
      adjointGateCount cs=adjointGateCount ca+adjointGateCount cb+2 ∧
      evaluate Q' (adjointCircuit cs)=(evaluate Q' cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=adjointQueryCount ca+adjointQueryCount cb ∧
      adjointGateCount (adjointCircuit cs)=adjointGateCount ca+adjointGateCount cb+2 := by
  try dsimp only
  have hpa := seed_word_encoding (leftEquiv (T := T) e) t ((layout e).apply Q) ca A L B α ε hA
  rw [left_query] at hpa
  have hpb : compress (seedFrame (rightEquiv (S := S) f) s*F)
      (evaluate (parallelOracle (J := S × T) Q) ((layout (rightEquiv f)).word cb))
      (seedFrame (rightEquiv f) s*R)=compress F (evaluate ((layout f).apply Q) cb) R := by
    rw [← right_query f Q,Wiring.word_evaluate,seed_compress]
  have hfa := Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (seedFrame_isometry (rightEquiv (S := S) f) s) hF
  have hra := Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (seedFrame_isometry (rightEquiv (S := S) f) s) hR
  have hc := TwoFrameProductWordCandidate.negative_product_consumer
    (parallelOracle (J := S × T) Q) (parallelOracle_unitary hQ)
    ((layout (leftEquiv e)).word ca) ((layout (rightEquiv f)).word cb)
    ((layout (leftEquiv e)).word_wellFormed ca ha) ((layout (rightEquiv f)).word_wellFormed cb hb)
    (seedFrame (leftEquiv e) t*L) (seedFrame (rightEquiv f) s*F) (seedFrame (leftEquiv e) t*B)
    (seedFrame (rightEquiv f) s*R) hfa hra A α ε hpa
  try dsimp only at hc
  rw [hpb] at hc
  have hca := (layout (leftEquiv (T := T) e)).word_counts ca
  have hcb := (layout (rightEquiv (S := S) f)).word_counts cb
  rw [hca.1,hca.2,hcb.1,hcb.2] at hc
  refine ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2,?_,?_⟩
  · simpa only [adjointQueryCount_adjointCircuit] using! hc.2.2.1
  · simpa only [adjointGateCount_adjointCircuit] using! hc.2.2.2.1

#print axioms negative_product
end Qatlib.SharedSourceProductCandidate
