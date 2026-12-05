import QatlibOpenQuestions.Concepts.ResolventCompiler.TwoFrameBridge
import QatlibOpenQuestions.Concepts.ResolventCompiler.SpectatorQueryLayout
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

/-! OQ source-PR candidate. The doubled product query is literally one
original source call with a spectator bit and public coordinate change.
Parallel copies of an existing layout retain this same interpretation. -/
set_option autoImplicit false
namespace Qatlib.DoubledSourceLayoutCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate SpectatorQueryLayoutCandidate

def sumCoordinates (H : Type) : Bool × H ≃ H ⊕ H where
  toFun x := if x.1 then Sum.inr x.2 else Sum.inl x.2
  invFun x := x.elim (fun h => (false,h)) (fun h => (true,h))
  left_inv x := by rcases x with ⟨b,h⟩; cases b <;> rfl
  right_inv x := by cases x <;> rfl

variable {H G S T : Type} [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

theorem doubled_query (Q : Matrix H H ℂ) : TwoFrameBridgeCandidate.doubledWiring.apply Q=
    relabelGate (sumCoordinates H) (parallelOracle (J := Bool) Q) := by
  ext i j
  cases i <;> cases j <;>
    simp [TwoFrameBridgeCandidate.doubledWiring,relabelGate,Matrix.reindex_apply,
      Matrix.submatrix_apply,parallelOracle,select,sumCoordinates,Matrix.fromBlocks]

theorem doubled_source (e : S × H ≃ G) (Q : Matrix H H ℂ) :
    TwoFrameBridgeCandidate.doubledWiring.apply ((layout e).apply Q)=
      (layout (composeEquiv e (sumCoordinates G))).apply Q := by
  rw [doubled_query]
  exact layout_comp_apply e (sumCoordinates G) Q

theorem parallel_source (e : S × H ≃ G) (Q : Matrix H H ℂ) :
    parallelOracle (J := T) ((layout e).apply Q)=
      (layout (composeEquiv e (Equiv.refl (T × G)))).apply Q := by
  have h := layout_comp_apply e (Equiv.refl (T × G)) Q
  change relabelGate (Equiv.refl (T × G)) (parallelOracle (J := T) ((layout e).apply Q))=_ at h
  simpa only [relabelGate_refl] using h

#print axioms doubled_source
#print axioms parallel_source
end Qatlib.DoubledSourceLayoutCandidate
