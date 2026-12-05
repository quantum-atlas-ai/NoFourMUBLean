module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.RootResolventMoments
public import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. Integer Fourier moments reduce modulo the
finite grid size before the power bound is applied. This covers both
the positive-index zero column and negative-index zero row. -/
set_option autoImplicit false
namespace Qatlib.IntegerResolventMomentsCandidate
open Matrix FiniteRootPolynomialCandidate RootResolventMomentsCandidate
open scoped BigOperators
open scoped BigOperators Matrix.Norms.L2Operator

def residue (n : ℕ) (hn : 0 < n) (c : ℤ) : Fin n :=
  ⟨(c%(n : ℤ)).toNat,by
    have h0 := Int.emod_nonneg c (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos c (by exact_mod_cast hn : (0 : ℤ) < n)
    omega⟩

theorem residue_value (n : ℕ) (hn : 0 < n) (c : ℤ) : ((residue n hn c).val : ℤ)=c%(n : ℤ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg c (by exact_mod_cast hn.ne'))

theorem phase_residue (n : ℕ) (hn : 0 < n) (c : ℤ) (j : Fin n) :
    primRoot n^((j : ℤ)*c)=primRoot n^((j : ℤ)*((residue n hn c).val : ℤ)) := by
  rw [residue_value]
  have hc : c=c%(n : ℤ)+(n : ℤ)*(c/(n : ℤ)) := (Int.emod_add_mul_ediv c (n : ℤ)).symm
  calc
    _ = primRoot n^((j : ℤ)*(c%(n : ℤ))+(n : ℤ)*((j : ℤ)*(c/(n : ℤ)))) := by
      congr 1
      conv_lhs => rw [hc]
      ring
    _ = _ := by
      rw [zpow_add₀ (primRoot_ne_zero n),_root_.zpow_mul (primRoot n) (n : ℤ) ((j : ℤ)*(c/(n : ℤ))),
        primRoot_zpow_natCast_eq_one hn,
        _root_.one_zpow,mul_one]

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def moment (n : ℕ) (c : ℤ) (M B : Matrix I I ℂ) : Matrix I I ℂ :=
  (n : ℂ)⁻¹ • (∑ j : Fin n, primRoot n^((j : ℤ)*c) • inverseBlock n j M B)

theorem moment_eq (n : ℕ) (hn : 0 < n) (c : ℤ) (M B : Matrix I I ℂ) :
    moment n c M B=M^(residue n hn c).val*B := by
  unfold moment
  simp_rw [phase_residue n hn c]
  exact RootResolventMomentsCandidate.moment n hn (residue n hn c) M B

theorem moment_bound (n : ℕ) (hn : 0 < n) (c : ℤ) (M B : Matrix I I ℂ) (r : ℝ)
    (h : ∀ m : Fin n, ‖M^m.val*B‖ ≤ r) : ‖moment n c M B‖ ≤ r := by
  rw [moment_eq n hn]
  exact h (residue n hn c)

#print axioms moment_eq
#print axioms moment_bound
end Qatlib.IntegerResolventMomentsCandidate
