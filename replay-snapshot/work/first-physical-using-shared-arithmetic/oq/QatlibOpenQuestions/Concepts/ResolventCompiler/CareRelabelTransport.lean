import QatlibOpenQuestions.Concepts.ResolventCompiler.CareUnitaryTransport
import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit

/-! OQ source-PR candidate. Public data reindexing transports the
complete graph kernel, CARE and left-half-plane eigenpair condition.
No runtime change of unknown basis is introduced. -/
set_option autoImplicit false
namespace Qatlib.CareRelabelTransportCandidate
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral GraphColumnRecoveryCandidate CareUnitaryTransportCandidate
open scoped Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
open scoped Matrix Matrix.Norms.L2Operator

def outer (e : I ≃ J) : Bool × I ≃ Bool × J := Equiv.prodCongr (Equiv.refl Bool) e

omit [Fintype I] [Fintype J] in
theorem graph_reindex (e : I ≃ J) (X : Matrix I I ℂ) :
    graph (relabelGate e X)=(graph X).submatrix (outer e).symm e.symm := by
  ext ⟨b,i⟩ j
  cases b <;> simp [graph,GridBlockNormCandidate.column,relabelGate,Matrix.reindex_apply,
    Matrix.submatrix_apply,outer,Matrix.one_apply]

omit [Fintype I] [Fintype J] in
theorem row_reindex (e : I ≃ J) (X : Matrix I I ℂ) :
    row (relabelGate e X)=(row X).submatrix e.symm (outer e).symm := by
  ext i ⟨b,j⟩
  cases b <;> simp [row,GridBlockNormCandidate.row,relabelGate,Matrix.reindex_apply,
    Matrix.submatrix_apply,outer,Matrix.one_apply]

theorem graph_identities (e : I ≃ J) (P : Matrix (Bool × I) (Bool × I) ℂ) (X : Matrix I I ℂ)
    (hgraph : P*graph X=0) (hrow : row X*P=row X) :
    relabelGate (outer e) P*graph (relabelGate e X)=0 ∧
      row (relabelGate e X)*relabelGate (outer e) P=row (relabelGate e X) := by
  rw [graph_reindex,row_reindex]
  change P.submatrix (outer e).symm (outer e).symm*(graph X).submatrix (outer e).symm e.symm=0 ∧
    (row X).submatrix e.symm (outer e).symm*P.submatrix (outer e).symm (outer e).symm=
      (row X).submatrix e.symm (outer e).symm
  constructor
  · rw [Matrix.submatrix_mul_equiv,hgraph]
    rfl
  · rw [Matrix.submatrix_mul_equiv,hrow]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem relabel_adjoint (e : I ≃ J) (A : Matrix I I ℂ) :
    (relabelGate e A)ᴴ=relabelGate e Aᴴ := by
  ext i j
  rfl

theorem care_transport (e : I ≃ J) (A G Q X : Matrix I I ℂ)
    (hcare : Aᴴ*X+X*A-X*G*X+Q=0) :
    (relabelGate e A)ᴴ*relabelGate e X+relabelGate e X*relabelGate e A-
      relabelGate e X*relabelGate e G*relabelGate e X+relabelGate e Q=0 := by
  have hadd (M N : Matrix I I ℂ) : relabelGate e M+relabelGate e N=relabelGate e (M+N) := rfl
  have hsub (M N : Matrix I I ℂ) : relabelGate e M-relabelGate e N=relabelGate e (M-N) := rfl
  simp only [relabel_adjoint,← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,hadd,hsub,hcare]
  rfl

theorem closed_loop_transport (e : I ≃ J) (A G X : Matrix I I ℂ) :
    relabelGate e A-relabelGate e G*relabelGate e X=relabelGate e (A-G*X) := by
  rw [← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul]
  rfl

omit [DecidableEq I] [DecidableEq J] in
theorem left_half_plane_transport (e : I ≃ J) (A : Matrix I I ℂ)
    (hA : LeftHalfPlane A) : LeftHalfPlane (relabelGate e A) := by
  intro z v hv heigen
  have hv' : (fun i => v (e i))≠0 := by
    intro h
    apply hv
    funext j
    have hj := congrFun h (e.symm j)
    simpa only [Equiv.apply_symm_apply,Pi.zero_apply] using hj
  have he : A *ᵥ (fun i => v (e i))=z • (fun i => v (e i)) := by
    change A.submatrix e.symm e.symm *ᵥ v=z • v at heigen
    rw [Matrix.submatrix_mulVec_equiv] at heigen
    funext i
    have hi := congrFun heigen (e i)
    simpa only [Function.comp_apply,Function.comp_def,Equiv.symm_symm,Equiv.symm_apply_apply,Pi.smul_apply] using! hi
  exact hA z _ hv' he

#print axioms graph_identities
#print axioms care_transport
#print axioms left_half_plane_transport
end Qatlib.CareRelabelTransportCandidate
