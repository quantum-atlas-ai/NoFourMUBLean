module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.WiredAdjointWord
public import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws

@[expose] public section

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
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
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
OQ source-PR candidate. Public coordinate layouts preserve all work; counted
source words remain explicit. Known-factor production, controlled implementation
and finite synthesis are paid input obligations, distinct from macro counts.
-/
set_option autoImplicit false
namespace Qatlib.FreshKnownFactorsCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate

def leftEquiv (J K I : Type) : K × (J × I) ≃ (J × K) × I where
  toFun | (k,(j,i)) => ((j,k),i)
  invFun | ((j,k),i) => (k,(j,i))
  left_inv _ := rfl
  right_inv _ := rfl

variable {J K I : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I]

noncomputable def leftWiring : Wiring (J × I) ((J × K) × I) :=
  (relabelWiring (leftEquiv J K I)).comp (parallelWiring K)

noncomputable def rightWiring : Wiring (K × I) ((J × K) × I) :=
  (relabelWiring (Equiv.prodAssoc J K I).symm).comp (parallelWiring J)

theorem leftWiring_apply (U : Matrix (J × I) (J × I) ℂ) :
    (leftWiring (J := J) (K := K) (I := I)).apply U=independentLiftLeft U := by
  ext ⟨⟨j,k⟩,i⟩ ⟨⟨j',k'⟩,i'⟩
  simp [leftWiring,Wiring.comp,relabelWiring,parallelWiring,leftEquiv,parallelOracle,select,
    relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,independentLiftLeft,mul_ite]

theorem rightWiring_apply (U : Matrix (K × I) (K × I) ℂ) :
    (rightWiring (J := J) (K := K) (I := I)).apply U=independentLiftRight U := by
  ext ⟨⟨j,k⟩,i⟩ ⟨⟨j',k'⟩,i'⟩
  simp [rightWiring,Wiring.comp,relabelWiring,parallelWiring,parallelOracle,select,
    relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,independentLiftRight,ite_mul]

/-- The known factor has its own success register; the unknown source remains
an actual counted word, lifted by a known spectator/reindex wiring. -/
noncomputable def prependWord (D : Matrix (J × I) (J × I) ℂ) (body : List (AdjointStep (K × I))) :
    List (AdjointStep ((J × K) × I)) :=
  .gate (independentLiftLeft D) :: rightWiring.word body

noncomputable def appendWord (body : List (AdjointStep (J × I))) (D : Matrix (K × I) (K × I) ℂ) :
    List (AdjointStep ((J × K) × I)) :=
  leftWiring.word body ++ [.gate (independentLiftRight D)]

theorem prepend_evaluate (D : Matrix (J × I) (J × I) ℂ)
    (O : Matrix (K × I) (K × I) ℂ) (body : List (AdjointStep (K × I))) :
    evaluate (rightWiring.apply O) (prependWord D body)=
      independentLiftLeft D*independentLiftRight (evaluate O body) := by
  simp only [prependWord,evaluate,instructionMatrix]
  rw [Wiring.word_evaluate,rightWiring_apply]

theorem append_evaluate (D : Matrix (K × I) (K × I) ℂ)
    (O : Matrix (J × I) (J × I) ℂ) (body : List (AdjointStep (J × I))) :
    evaluate (leftWiring.apply O) (appendWord body D)=
      independentLiftLeft (evaluate O body)*independentLiftRight D := by
  simp only [appendWord,evaluate_append,evaluate,instructionMatrix,Matrix.mul_one]
  rw [Wiring.word_evaluate,leftWiring_apply]

theorem prepend_consumer (D : Matrix (J × I) (J × I) ℂ) (D₀ : Matrix I I ℂ) (j : J)
    (hD : ProjectedUnitaryEncoding D₀ D (encodingFiber j) (encodingFiber j))
    (O : Matrix (K × I) (K × I) ℂ) (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ)
    (body : List (AdjointStep (K × I))) (hb : WellFormedAdjointCircuit body)
    (B : Matrix I I ℂ) (k : K)
    (hB : ProjectedUnitaryEncoding B (evaluate O body) (encodingFiber k) (encodingFiber k)) :
    WellFormedAdjointCircuit (prependWord D body) ∧
      ProjectedUnitaryEncoding (D₀*B) (evaluate (rightWiring.apply O) (prependWord D body))
        (encodingFiber (j,k)) (encodingFiber (j,k)) ∧
      adjointQueryCount (prependWord D body)=adjointQueryCount body ∧
      adjointGateCount (prependWord D body)=adjointGateCount body+1 := by
  have hw : WellFormedAdjointCircuit (prependWord D body) :=
    (WellFormedAdjointCircuit.gate_cons_iff _ _).mpr
      ⟨independentLiftLeft_unitary hD.unitary,rightWiring.word_wellFormed body hb⟩
  have he : compress (encodingFiber (j,k)) (evaluate (rightWiring.apply O) (prependWord D body))
      (encodingFiber (j,k))=D₀*B := by
    rw [prepend_evaluate]
    exact ((independent_ancilla_lift_laws j k D (evaluate O body)).2.2.2.2).trans
      (by rw [hD.encoded,hB.encoded])
  have hc := (rightWiring (J := J)).word_counts body
  refine ⟨hw,⟨hw.evaluate_unitary (rightWiring.unitary O hO),encodingFiber_isIsometry _,
    encodingFiber_isIsometry _,he⟩,?_,?_⟩
  · simpa only [prependWord,adjointQueryCount,zero_add] using hc.1
  · simpa only [prependWord,adjointGateCount,add_comm] using congrArg (fun n => 1+n) hc.2

theorem append_consumer (D : Matrix (K × I) (K × I) ℂ) (D₀ : Matrix I I ℂ) (k : K)
    (hD : ProjectedUnitaryEncoding D₀ D (encodingFiber k) (encodingFiber k))
    (O : Matrix (J × I) (J × I) ℂ) (hO : O ∈ Matrix.unitaryGroup (J × I) ℂ)
    (body : List (AdjointStep (J × I))) (hb : WellFormedAdjointCircuit body)
    (B : Matrix I I ℂ) (j : J)
    (hB : ProjectedUnitaryEncoding B (evaluate O body) (encodingFiber j) (encodingFiber j)) :
    WellFormedAdjointCircuit (appendWord body D) ∧
      ProjectedUnitaryEncoding (B*D₀) (evaluate (leftWiring.apply O) (appendWord body D))
        (encodingFiber (j,k)) (encodingFiber (j,k)) ∧
      adjointQueryCount (appendWord body D)=adjointQueryCount body ∧
      adjointGateCount (appendWord body D)=adjointGateCount body+1 := by
  have hd : WellFormedAdjointCircuit ([.gate (independentLiftRight D)] : List (AdjointStep ((J × K) × I))) := by
    simpa using independentLiftRight_unitary (J := J) hD.unitary
  have hw : WellFormedAdjointCircuit (appendWord body D) :=
    (leftWiring.word_wellFormed body hb).append hd
  have he : compress (encodingFiber (j,k)) (evaluate (leftWiring.apply O) (appendWord body D))
      (encodingFiber (j,k))=B*D₀ := by
    rw [append_evaluate]
    exact ((independent_ancilla_lift_laws j k (evaluate O body) D).2.2.2.2).trans
      (by rw [hB.encoded,hD.encoded])
  have hc := (leftWiring (K := K)).word_counts body
  refine ⟨hw,⟨hw.evaluate_unitary (leftWiring.unitary O hO),encodingFiber_isIsometry _,
    encodingFiber_isIsometry _,he⟩,?_,?_⟩
  · simpa only [appendWord,adjointQueryCount_append,adjointQueryCount,add_zero] using hc.1
  · simpa only [appendWord,adjointGateCount_append,adjointGateCount,add_zero] using
      congrArg (fun n => n+1) hc.2

#print axioms prepend_consumer
#print axioms append_consumer
end Qatlib.FreshKnownFactorsCandidate
