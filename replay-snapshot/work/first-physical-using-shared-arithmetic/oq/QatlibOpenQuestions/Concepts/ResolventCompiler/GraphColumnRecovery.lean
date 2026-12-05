module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.FullColumnPseudoinverse
public import QatlibOpenQuestions.Concepts.ResolventCompiler.GridBlockNorm

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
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
/-! OQ source-PR candidate. Recover a graph from the complete columns
of a projector whose kernel is that graph. The two graph identities
remain explicit until supplied by the physical spectral construction.
This is the right-half-plane column convention, including its minus sign. -/
set_option autoImplicit false
namespace Qatlib.GraphColumnRecoveryCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def graph (X : Matrix I I ℂ) : Matrix (Bool × I) I ℂ :=
  GridBlockNormCandidate.column (fun b : Bool => if b then X else 1)
noncomputable def row (X : Matrix I I ℂ) : Matrix I (Bool × I) ℂ :=
  GridBlockNormCandidate.row (fun b : Bool => if b then 1 else -X)
noncomputable def column (P : Matrix (Bool × I) (Bool × I) ℂ) (b : Bool) : Matrix (Bool × I) I ℂ :=
  P*encodingFiber b

theorem graph_split (X : Matrix I I ℂ) :
    graph X=encodingFiber false+encodingFiber true*X := by
  ext ⟨b,i⟩ j
  cases b <;> simp [graph,GridBlockNormCandidate.column,encodingFiber,Matrix.mul_apply,Matrix.one_apply]

theorem row_fibers (X : Matrix I I ℂ) :
    row X*encodingFiber false= -X ∧ row X*encodingFiber true=(1 : Matrix I I ℂ) := by
  constructor <;> ext i j <;>
    simp [row,GridBlockNormCandidate.row,encodingFiber,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

theorem graph_columns (P : Matrix (Bool × I) (Bool × I) ℂ) (X : Matrix I I ℂ) :
    P*graph X=column P false+column P true*X := by
  rw [graph_split,Matrix.mul_add]
  simp only [column,Matrix.mul_assoc]

theorem column_left_inverse (P : Matrix (Bool × I) (Bool × I) ℂ) (X : Matrix I I ℂ)
    (hrow : row X*P=row X) : row X*column P true=1 := by
  rw [column,← Matrix.mul_assoc,hrow,(row_fibers X).2]

theorem row_norm_bound (X : Matrix I I ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hbound : 1+‖X‖^2 ≤ r^2) : ‖row X‖ ≤ r := by
  have h := GridBlockNormCandidate.row_sq_norm (fun b : Bool => if b then (1 : Matrix I I ℂ) else -X)
  simp only [Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,norm_neg] at h
  have hi : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := l2_norm_unitary_le_one (Submonoid.one_mem _)
  change ‖row X‖^2 ≤ ‖(1 : Matrix I I ℂ)‖^2+‖X‖^2 at h
  nlinarith only [h,hi,norm_nonneg (1 : Matrix I I ℂ),hr,hbound,norm_nonneg (row X)]

theorem column_recovery (P : Matrix (Bool × I) (Bool × I) ℂ) (X : Matrix I I ℂ)
    (hgraph : P*graph X=0) (hrow : row X*P=row X) :
    -(matrixPseudoinverse (column P true)*column P false)=X := by
  have hleft := FullColumnPseudoinverseCandidate.pseudoinverse_left
    (column P true) (row X) (column_left_inverse P X hrow)
  rw [graph_columns] at hgraph
  have he := congrArg (fun M => matrixPseudoinverse (column P true)*M) hgraph
  simp only [Matrix.mul_add,Matrix.mul_zero,← Matrix.mul_assoc,hleft,Matrix.one_mul] at he
  calc
    _ = -(matrixPseudoinverse (column P true)*column P false)+
        (matrixPseudoinverse (column P true)*column P false+X) := by rw [he,add_zero]
    _ = X := by abel

theorem column_gap (P : Matrix (Bool × I) (Bool × I) ℂ) (X : Matrix I I ℂ)
    (hrow : row X*P=row X) (r : ℝ) (hr : 0 < r) (hbound : 1+‖X‖^2 ≤ r^2) :
    ‖matrixPseudoinverse (column P true)‖ ≤ r ∧
      ∀ i : Fin (Fintype.card I), 0 < matrixSingularValues (column P true) i ∧
        r⁻¹ ≤ matrixSingularValues (column P true) i := by
  have hL := column_left_inverse P X hrow
  have hn := row_norm_bound X r hr.le hbound
  exact ⟨(FullColumnPseudoinverseCandidate.pseudoinverse_norm _ _ hL).trans hn,
    FullColumnPseudoinverseCandidate.singular_gap _ _ hL r hr hn⟩

#print axioms column_recovery
#print axioms column_gap
end Qatlib.GraphColumnRecoveryCandidate
