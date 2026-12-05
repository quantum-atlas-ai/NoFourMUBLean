import QatlibOpenQuestions.Concepts.ResolventCompiler.ActualSymmetrization
import QatlibOpenQuestions.Concepts.ResolventCompiler.WiredAdjointWord
import QatlibOpenQuestions.Concepts.ResolventCompiler.ControlledSourceLowering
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
OQ candidate retained for Dev review. Known-gate unitarity alone does not
certify oracle independence, data production or elementary implementation.
The actual public producer and its access model retain those obligations.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
namespace Qatlib.SymmetrizedSourceWiringCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate ActualSymmetrizationCandidate

abbrev Rest {m : ℕ} (a : Fin m) (K : Type) := {b : Fin m // b≠a} → (Bool × K)
abbrev Spectators {m : ℕ} (a : Fin m) (L K : Type) := Bool × (L × Rest a K)
abbrev Payload {m : ℕ} (a : Fin m) (L K I : Type) := Spectators a L K × (K × I)
abbrev Whole (m : ℕ) (L K I : Type) := Bool × (L × (Bool × ((Fin m → (Bool × K)) × I)))

local instance finiteFunctionDecidableEq (A B : Type) [Fintype A] [DecidableEq B] :
    DecidableEq (A → B) := Fintype.decidablePiFintype

def portEquiv {m : ℕ} (a : Fin m) (L K I : Type) :
    ControlledSourceLoweringCandidate.Old (Payload a L K I) ≃ Whole m L K I where
  toFun
    | (p,(b,((t,(l,r)),(k,i)))) =>
      (t,(l,(p,((Equiv.funSplitAt a (Bool × K)).symm ((b,k),r),i))))
  invFun
    | (t,(l,(p,(f,i)))) =>
      let z := Equiv.funSplitAt a (Bool × K) f
      (p,(z.1.1,((t,(l,z.2)),(z.1.2,i))))
  left_inv x := by
    rcases x with ⟨p,b,⟨t,l,r⟩,k,i⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
  right_inv y := by
    rcases y with ⟨t,l,p,f,i⟩
    dsimp only
    rw [Equiv.symm_apply_apply]

variable {m : ℕ} (a : Fin m) (L K I : Type)
  [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

/-- Public layout operations on full matrices: sym-arm association, one fresh
slot, predicate control, coefficient label and attenuation spectators. -/
noncomputable def sourceWiring : Wiring (Bool × (K × I)) (Whole m L K I) :=
  (parallelWiring Bool).comp ((parallelWiring L).comp
    (controlWiring.comp ((freshWiring (Bool × K) I a).comp
      (relabelWiring (Equiv.prodAssoc Bool K I).symm))))

theorem sourceWiring_evaluate (O : Matrix (K × I) (K × I) ℂ)
    (body : List (AdjointStep (K × I))) :
    evaluate ((sourceWiring a L K I).apply (controlOracle O))
      ((sourceWiring a L K I).word (symWord body)) =
      TensorGate (1 : Matrix Bool Bool ℂ)
        (FreshPrefixCandidate.sourceOracle (L := L) a (tensorSource O body)) := by
  rw [Wiring.word_evaluate]
  change parallelOracle (J := Bool) _ = _
  rw [parallelOracle_eq_kronecker]
  rfl

/-- Full dirty-space source identity. In particular all non-selected slots'
symmetry flags are spectators, not hidden zero assumptions. -/
theorem sourceWiring_primitive (O : Matrix (K × I) (K × I) ℂ) :
    (sourceWiring a L K I).apply (controlOracle O) =
      relabelGate (portEquiv a L K I)
        (controlOracle (controlOracle (parallelOracle (J := Spectators a L K) O))) := by
  apply (Matrix.reindex (portEquiv a L K I).symm (portEquiv a L K I).symm).injective
  ext ⟨p,b,⟨t,l,r⟩,k,i⟩ ⟨p',b',⟨t',l',r'⟩,k',i'⟩
  have hr (v : Bool × K) (z : Rest a K) :
      (fun j : {b : Fin m // b≠a} => if (j : Fin m)=a then v else z j)=z := by
    funext j
    exact if_neg j.property
  cases p <;> cases b <;> cases p' <;> cases b' <;>
    simp [sourceWiring,Wiring.comp,parallelWiring,controlWiring,freshWiring,relabelWiring,
      freshLift_reindex,freshSlotEquiv,portEquiv,parallelOracle,controlOracle,select,
      relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,TensorGate,
      Matrix.kroneckerMap_apply,Matrix.one_apply]
  all_goals simp only [hr,← ite_and]
  all_goals congr 1
  all_goals apply propext
  all_goals tauto

end Qatlib.SymmetrizedSourceWiringCandidate
