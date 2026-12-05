import QatlibOpenQuestions.Concepts.ResolventCompiler.SpectatorQueryLayout
import QatlibOpenQuestions.Concepts.ResolventCompiler.GuardedSourceCompiler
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

/-! OQ source-PR candidate. Two bodies with different spectator layouts
can use the same original source register after independent spectator
allocation. These are explicit coordinate/permutation wirings, not an
assumed unit-cost arbitrary algebra homomorphism. -/
set_option autoImplicit false
namespace Qatlib.SharedSourceLayoutCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate SpectatorQueryLayoutCandidate

variable {H S T G K : Type} [Fintype H] [DecidableEq H]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K]

def leftEquiv (e : S × H ≃ G) : T × G ≃ (S × T) × H where
  toFun x := (((e.symm x.2).1,x.1),(e.symm x.2).2)
  invFun x := (x.1.2,e (x.1.1,x.2))
  left_inv x := by simp
  right_inv x := by simp

def rightEquiv (e : T × H ≃ K) : S × K ≃ (S × T) × H where
  toFun x := ((x.1,(e.symm x.2).1),(e.symm x.2).2)
  invFun x := (x.1.1,e (x.1.2,x.2))
  left_inv x := by simp
  right_inv x := by simp

theorem left_query (e : S × H ≃ G) (Q : Matrix H H ℂ) :
    (layout (leftEquiv (T := T) e)).apply ((layout e).apply Q)=parallelOracle (J := S × T) Q := by
  ext ⟨⟨s,t⟩,h⟩ ⟨⟨s',t'⟩,h'⟩
  simp [layout,Wiring.comp,relabelWiring,parallelWiring,relabelGate,Matrix.reindex_apply,
    Matrix.submatrix_apply,parallelOracle,select,leftEquiv,← ite_and,and_comm]

theorem right_query (e : T × H ≃ K) (Q : Matrix H H ℂ) :
    (layout (rightEquiv (S := S) e)).apply ((layout e).apply Q)=parallelOracle (J := S × T) Q := by
  ext ⟨⟨s,t⟩,h⟩ ⟨⟨s',t'⟩,h'⟩
  simp [layout,Wiring.comp,relabelWiring,parallelWiring,relabelGate,Matrix.reindex_apply,
    Matrix.submatrix_apply,parallelOracle,select,rightEquiv,← ite_and]

noncomputable def seedFrame (e : S × H ≃ G) (s : S) : Matrix G H ℂ :=
  coordinateFrame e*encodingFiber s

theorem seedFrame_isometry (e : S × H ≃ G) (s : S) : IsIsometry (seedFrame e s) :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (coordinateFrame_isometry e) (encodingFiber_isIsometry s)

theorem parallel_fiber (Q : Matrix H H ℂ) (s : S) :
    parallelOracle (J := S) Q*encodingFiber s=encodingFiber s*Q := by
  ext ⟨t,i⟩ j
  change (∑ x : S × H, parallelOracle (J := S) Q (t,i) x*encodingFiber s x j)=
    ∑ z : H, encodingFiber s (t,i) z*Q z j
  by_cases ht : t=s <;>
    simp [parallelOracle,select,encodingFiber,Fintype.sum_prod_type,ht,eq_comm,ite_and]
  intro h
  exact (ht h.symm).elim

theorem seedFrame_transport (e : S × H ≃ G) (s : S) (U : Matrix H H ℂ) :
    (layout e).apply U*seedFrame e s=seedFrame e s*U := by
  unfold seedFrame
  change relabelGate e (parallelOracle (J := S) U)*(coordinateFrame e*encodingFiber s)=_
  erw [← Matrix.mul_assoc,coordinateFrame_action,Matrix.mul_assoc,parallel_fiber,Matrix.mul_assoc]
  rfl

#print axioms left_query
#print axioms right_query
#print axioms seedFrame_transport
end Qatlib.SharedSourceLayoutCandidate
