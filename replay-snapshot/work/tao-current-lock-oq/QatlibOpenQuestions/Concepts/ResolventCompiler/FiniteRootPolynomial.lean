module

public import Qatlib.Concepts.SpectralFilter.PhaseReadout.PhaseEstimation
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse

@[expose] public section

open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. Exact finite root-of-unity polynomial
identities for the ideal grid certificate. No norm(M)<1, inverse oracle,
spectral decomposition or infinite-series truncation is assumed. -/
set_option autoImplicit false
namespace Qatlib.FiniteRootPolynomialCandidate
open Matrix
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def polynomial (n : ℕ) (z : ℂ) (M : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ k ∈ Finset.range n, (z • M)^k

theorem polynomial_expansion (n : ℕ) (z : ℂ) (M : Matrix I I ℂ) :
    polynomial n z M=∑ k : Fin n, z^k.val • M^k.val := by
  simp only [polynomial,smul_pow]
  exact (Fin.sum_univ_eq_sum_range (fun k => z^k • M^k) n).symm

theorem polynomial_left (n : ℕ) (z : ℂ) (M : Matrix I I ℂ) (hz : z^n=1) :
    (1-z • M)*polynomial n z M=1-M^n := by
  rw [polynomial,mul_neg_geom_sum,smul_pow,hz,one_smul]

theorem polynomial_right (n : ℕ) (z : ℂ) (M : Matrix I I ℂ) (hz : z^n=1) :
    polynomial n z M*(1-z • M)=1-M^n := by
  rw [polynomial,geom_sum_mul_neg,smul_pow,hz,one_smul]

noncomputable def rootPhase (n : ℕ) (j : Fin n) : ℂ := primRoot n^(-(j : ℤ))

theorem rootPhase_pow (n : ℕ) (hn : 0 < n) (j : Fin n) : rootPhase n j^n=1 := by
  rw [rootPhase,← zpow_natCast (primRoot n^(-(j : ℤ))) n,← _root_.zpow_mul,mul_comm,_root_.zpow_mul,
    primRoot_zpow_natCast_eq_one hn,_root_.one_zpow]

theorem character_sum (n : ℕ) (hn : 0 < n) (m k : Fin n) :
    (∑ j : Fin n, primRoot n^((j : ℤ)*(m : ℤ))*(rootPhase n j)^k.val)=
      if m=k then (n : ℂ) else 0 := by
  have ht (j : Fin n) : primRoot n^((j : ℤ)*(m : ℤ))*(rootPhase n j)^k.val=
      primRoot n^(((m : ℤ)-(k : ℤ))*(j : ℤ)) := by
    rw [rootPhase,← zpow_natCast (primRoot n^(-(j : ℤ))) k.val,← _root_.zpow_mul,
      ← zpow_add₀ (primRoot_ne_zero n)]
    congr 1
    ring
  simp_rw [ht]
  by_cases hmk : m=k
  · subst k
    simp
  · rw [if_neg hmk]
    apply sum_primRoot_zpow hn
    intro hdvd
    have hm : (m.val : ℤ) < (n : ℤ) := by exact_mod_cast m.isLt
    have hk : (k.val : ℤ) < (n : ℤ) := by exact_mod_cast k.isLt
    have habs : |((m.val : ℤ)-k.val)| < (n : ℤ) := abs_sub_lt_iff.mpr ⟨by omega,by omega⟩
    have hzero : (m.val : ℤ)-k.val=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by
      rw [Int.abs_eq_natAbs] at habs
      exact_mod_cast habs)
    exact hmk (Fin.ext (by omega))

theorem moment_sum (n : ℕ) (hn : 0 < n) (m : Fin n) (M : Matrix I I ℂ) :
    (∑ j : Fin n, primRoot n^((j : ℤ)*(m : ℤ)) • polynomial n (rootPhase n j) M)=
      (n : ℂ) • M^m.val := by
  simp_rw [polynomial_expansion,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k : Fin n, (∑ j : Fin n, primRoot n^((j : ℤ)*(m : ℤ))*(rootPhase n j)^k.val) • M^k.val := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_smul]
    _ = _ := by simp_rw [character_sum n hn]; simp

theorem normalized_moment (n : ℕ) (hn : 0 < n) (m : Fin n) (M : Matrix I I ℂ) :
    (n : ℂ)⁻¹ • (∑ j : Fin n, primRoot n^((j : ℤ)*(m : ℤ)) • polynomial n (rootPhase n j) M)=M^m.val := by
  rw [moment_sum n hn,smul_smul,inv_mul_cancel₀ (by exact_mod_cast hn.ne'),one_smul]

#print axioms polynomial_left
#print axioms polynomial_right
#print axioms normalized_moment
end Qatlib.FiniteRootPolynomialCandidate
