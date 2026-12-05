module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.ReciprocalChebyshevData

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
/-! OQ source-PR candidate. A public integer PREP precision pays its actual
normalization mass and leaves half the error for polynomial approximation. -/
set_option autoImplicit false
namespace Qatlib.FiniteReciprocalPrecisionCandidate
open ReciprocalChebyshevDataCandidate

def prepBits (J p : ℕ) : ℕ := p+1+Nat.clog 2 (256*J*(J+1))

theorem prep_budget (b J p : ℕ) (hJ : 1 ≤ J) :
    (mass b J : ℝ)*(64*((J+1 : ℕ) : ℝ)/(2 : ℝ)^prepBits J p) ≤ ((2 : ℝ)^(p+1))⁻¹ := by
  let s := Nat.clog 2 (256*J*(J+1))
  have hm : (mass b J : ℝ) ≤ 4*(J : ℝ) := by exact_mod_cast mass_bound b J hJ
  have hp : (256 : ℝ)*J*(J+1) ≤ (2 : ℝ)^s := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (256*J*(J+1))
  have hn : (mass b J : ℝ)*(64*((J+1 : ℕ) : ℝ)) ≤ (2 : ℝ)^s := by
    have h := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ 64*((J+1 : ℕ) : ℝ))
    push_cast at h ⊢
    nlinarith
  calc
    _ = ((mass b J : ℝ)*(64*((J+1 : ℕ) : ℝ)))/(2 : ℝ)^prepBits J p := by ring
    _ ≤ (2 : ℝ)^s/(2 : ℝ)^prepBits J p := div_le_div_of_nonneg_right hn (by positivity)
    _ = _ := by unfold prepBits; change (2 : ℝ)^s/2^(p+1+s)=(2^(p+1))⁻¹; rw [pow_add]; field_simp

theorem total_budget (κ p : ℕ) (hκ : 2 ≤ κ) :
    ((2 : ℝ)^(p+1))⁻¹+(mass (cutoffB κ (p+1)) (cutoffJ κ (p+1)) : ℝ)*
      (64*((cutoffJ κ (p+1)+1 : ℕ) : ℝ)/(2 : ℝ)^prepBits (cutoffJ κ (p+1)) p) ≤
        ((2 : ℝ)^p)⁻¹ := by
  have h := prep_budget (cutoffB κ (p+1)) (cutoffJ κ (p+1)) p (cutoff_basics κ (p+1) hκ).2.2.1
  calc
    _ ≤ ((2 : ℝ)^(p+1))⁻¹+((2 : ℝ)^(p+1))⁻¹ := add_le_add le_rfl h
    _ = _ := by rw [pow_succ]; field_simp; norm_num

#print axioms prep_budget
#print axioms total_budget
end Qatlib.FiniteReciprocalPrecisionCandidate
