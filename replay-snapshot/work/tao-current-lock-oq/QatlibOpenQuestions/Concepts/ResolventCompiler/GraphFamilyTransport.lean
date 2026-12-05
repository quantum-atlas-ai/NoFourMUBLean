import QatlibOpenQuestions.Concepts.ResolventCompiler.UnitaryGraphTransport
import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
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

/-! OQ source-PR candidate. Assemble graph and annihilating-row
identities for an arbitrary finite family. A public permutation groups
the frequency index outside the two graph branches. -/
set_option autoImplicit false
namespace Qatlib.GraphFamilyTransportCandidate
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral GraphColumnRecoveryCandidate
open scoped Matrix
open scoped Matrix Matrix.Norms.L2Operator

def coordinates (G I : Type) : Bool × (G × I) ≃ G × (Bool × I) where
  toFun x := (x.2.1,(x.1,x.2.2))
  invFun x := (x.2.1,(x.1,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def selectRect {G R C : Type} [DecidableEq G] (A : G → Matrix R C ℂ) : Matrix (G × R) (G × C) ℂ :=
  fun i j => if i.1=j.1 then A i.1 i.2 j.2 else 0

theorem select_mul_rect {G R C : Type} [Fintype G] [DecidableEq G] [Fintype R]
    (A : G → Matrix R R ℂ) (B : G → Matrix R C ℂ) :
    select A*selectRect B=selectRect (fun g => A g*B g) := by
  ext ⟨g,i⟩ ⟨h,j⟩
  by_cases he : g=h
  · subst h
    simp [select,selectRect,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite,ite_mul]
  · simp [select,selectRect,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite,ite_mul,he]

theorem rect_mul_select {G R C : Type} [Fintype G] [DecidableEq G] [Fintype C]
    (A : G → Matrix R C ℂ) (B : G → Matrix C C ℂ) :
    selectRect A*select B=selectRect (fun g => A g*B g) := by
  ext ⟨g,i⟩ ⟨h,j⟩
  by_cases he : g=h
  · subst h
    simp [select,selectRect,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite,ite_mul]
  · simp [select,selectRect,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite,ite_mul,he]

variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

noncomputable def family (P : G → Matrix (Bool × I) (Bool × I) ℂ) :
    Matrix (Bool × (G × I)) (Bool × (G × I)) ℂ :=
  relabelGate (coordinates G I).symm (select P)

omit [Fintype G] [Fintype I] [DecidableEq I] in
theorem family_reindex (P : G → Matrix (Bool × I) (Bool × I) ℂ) :
    (family P).submatrix (coordinates G I).symm (coordinates G I).symm=select P := by
  ext x y
  simp [family,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply]

omit [Fintype G] [Fintype I] in
theorem graph_reindex (X : G → Matrix I I ℂ) :
    (graph (select X)).submatrix (coordinates G I).symm id=selectRect (fun g => graph (X g)) := by
  ext ⟨g,b,i⟩ ⟨h,j⟩
  cases b <;> by_cases he : g=h
  all_goals
    simp [graph,GridBlockNormCandidate.column,selectRect,select,Matrix.submatrix_apply,
      coordinates,Matrix.one_apply,he]

omit [Fintype G] [Fintype I] in
theorem row_reindex (X : G → Matrix I I ℂ) :
    (row (select X)).submatrix id (coordinates G I).symm=selectRect (fun g => row (X g)) := by
  ext ⟨g,i⟩ ⟨h,b,j⟩
  cases b <;> by_cases he : g=h
  all_goals
    simp [row,GridBlockNormCandidate.row,selectRect,select,Matrix.submatrix_apply,
      coordinates,Matrix.one_apply,he]

theorem graph_identities (P : G → Matrix (Bool × I) (Bool × I) ℂ) (X : G → Matrix I I ℂ)
    (hgraph : ∀ g, P g*graph (X g)=0) (hrow : ∀ g, row (X g)*P g=row (X g)) :
    family P*graph (select X)=0 ∧ row (select X)*family P=row (select X) := by
  have hg : (family P*graph (select X)).submatrix (coordinates G I).symm id=0 := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (coordinates G I).symm _,family_reindex,graph_reindex,
      select_mul_rect]
    simp only [hgraph]
    ext x y
    simp [selectRect]
  have hr : (row (select X)*family P).submatrix id (coordinates G I).symm=
      (row (select X)).submatrix id (coordinates G I).symm := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (coordinates G I).symm _,row_reindex,family_reindex,
      rect_mul_select]
    simp only [hrow]
  constructor
  · ext x y
    have h := congrArg (fun A => A (coordinates G I x) y) hg
    simpa only [Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq,Matrix.zero_apply] using h
  · ext x y
    have h := congrArg (fun A => A x (coordinates G I y)) hr
    simpa only [Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq] using h

#print axioms graph_identities
end Qatlib.GraphFamilyTransportCandidate
