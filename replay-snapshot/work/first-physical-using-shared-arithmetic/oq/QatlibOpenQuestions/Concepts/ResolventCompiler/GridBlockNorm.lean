module

public import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. Dimension-free block-column/row operator
norm bounds from a rectangular Gram identity. Empty data spaces are
included; only the number of grid blocks enters the constant bound. -/
set_option autoImplicit false
namespace Qatlib.GridBlockNormCandidate
open Matrix
open scoped BigOperators

variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
open scoped BigOperators Matrix.Norms.L2Operator

def column (A : G → Matrix I I ℂ) : Matrix (G × I) I ℂ := fun gi j => A gi.1 gi.2 j
def row (A : G → Matrix I I ℂ) : Matrix I (G × I) ℂ := fun i gj => A gj.1 i gj.2

omit [DecidableEq G] [DecidableEq I] in
theorem column_gram (A : G → Matrix I I ℂ) : (column A)ᴴ*column A=∑ g : G, (A g)ᴴ*A g := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,column,Fintype.sum_prod_type,Matrix.sum_apply]

omit [DecidableEq G] in
theorem column_sq_norm (A : G → Matrix I I ℂ) : ‖column A‖^2 ≤ ∑ g : G, ‖A g‖^2 := by
  calc
    _ = ‖(column A)ᴴ*column A‖ := by rw [Matrix.l2_opNorm_conjTranspose_mul_self,pow_two]
    _ = ‖∑ g : G, (A g)ᴴ*A g‖ := by rw [column_gram]
    _ ≤ ∑ g : G, ‖(A g)ᴴ*A g‖ := norm_sum_le _ _
    _ = _ := by simp only [Matrix.l2_opNorm_conjTranspose_mul_self,pow_two]

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
theorem row_adjoint_column (A : G → Matrix I I ℂ) : row A=(column (fun g => (A g)ᴴ))ᴴ := by
  ext i ⟨g,j⟩
  simp [row,column,Matrix.conjTranspose_apply]

theorem row_sq_norm (A : G → Matrix I I ℂ) : ‖row A‖^2 ≤ ∑ g : G, ‖A g‖^2 := by
  rw [row_adjoint_column,Matrix.l2_opNorm_conjTranspose]
  simpa only [Matrix.l2_opNorm_conjTranspose] using column_sq_norm (fun g => (A g)ᴴ)

omit [DecidableEq G] in
theorem column_bound (A : G → Matrix I I ℂ) (r : ℝ) (hr : 0 ≤ r) (hA : ∀ g, ‖A g‖ ≤ r) :
    ‖column A‖ ≤ r*Real.sqrt (Fintype.card G : ℝ) := by
  have hs : ∑ g : G, ‖A g‖^2 ≤ (Fintype.card G : ℝ)*r^2 := by
    calc
      _ ≤ ∑ _g : G, r^2 := Finset.sum_le_sum (fun g _ => by nlinarith [hA g,norm_nonneg (A g)])
      _ = _ := by simp
  have hsq : (r*Real.sqrt (Fintype.card G : ℝ))^2=r^2*(Fintype.card G : ℝ) := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have ht := (column_sq_norm A).trans hs
  have hn : 0 ≤ r*Real.sqrt (Fintype.card G : ℝ) := mul_nonneg hr (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (column A)]

theorem row_bound (A : G → Matrix I I ℂ) (r : ℝ) (hr : 0 ≤ r) (hA : ∀ g, ‖A g‖ ≤ r) :
    ‖row A‖ ≤ r*Real.sqrt (Fintype.card G : ℝ) := by
  rw [row_adjoint_column,Matrix.l2_opNorm_conjTranspose]
  exact column_bound (fun g => (A g)ᴴ) r hr (fun g => by simpa only [Matrix.l2_opNorm_conjTranspose] using hA g)

#print axioms column_sq_norm
#print axioms column_bound
#print axioms row_bound
end Qatlib.GridBlockNormCandidate
