module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearEdgePhysical
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoTerminalGeometry
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoWideGraphData
import Lean.Util.CollectAxioms

/-!
# The published Tao terminal cells give continuous vectors in their actual label balls
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoLinearEdge

open Qatlib.MUB.TaoGraph StageCTerminal TaoTerminal

/-- Finite-coordinate version of the original cycle-radius label, including
a free global phase. The displacement need not have mean zero. -/
def InPublishedLabel (a : Fin 155) (w : Fin 6 → ℂ) : Prop :=
  ∃ (g : ℂ) (x : Fin 6 → ℝ), ‖g‖ = 1 ∧
    Real.sqrt (∑ i, x i^2) ≤ actualLabelRadius a ∧
    ∀ i, w i = g * phasor (clusterMidpoint (TaoWideGraph.centre a) i + x i)

/-- Connect the bin encoder and the independently packed centres used by the graph. -/
def sameCentre (c : Cluster) : Bool := decide (
  ∀ j : Fin 5, digit c.center j.succ = 2*(TaoWideGraph.centre c.index j : ℤ) + 1)

private theorem center_matches (c : Cluster) (hc : sameCentre c = true) (i : Fin 6) :
    phase c.center i = clusterMidpoint (TaoWideGraph.centre c.index) i := by
  have h := of_decide_eq_true hc
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [phase, digit, clusterMidpoint]
  · change (digit c.center j.succ : ℝ) / 192 = _
    rw [h j]
    simp [clusterMidpoint]

private theorem length_add (v z : Fin 6 → ℝ) :
    Real.sqrt (∑ i, (v i + z i)^2) ≤ Real.sqrt (∑ i, v i^2) + Real.sqrt (∑ i, z i^2) := by
  have hv := Finset.sum_nonneg (s := Finset.univ) (fun (i : Fin 6) _ => sq_nonneg (v i))
  have hz := Finset.sum_nonneg (s := Finset.univ) (fun (i : Fin 6) _ => sq_nonneg (z i))
  have inner := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ v z
  have expand : (∑ i, (v i+z i)^2) = (∑ i, v i^2) + 2*(∑ i, v i*z i) + ∑ i, z i^2 := by
    simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton]
    ring
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [expand, add_sq, Real.sq_sqrt hv, Real.sq_sqrt hz]
  linarith

/-- Each wrap returned by the kernel for a retained midpoint yields all the
continuous vectors allowed by the original centred-bin estimate. -/
theorem retained_mem (c : Cluster) (ok : c.check = true) (aligned : sameCentre c = true)
    (u : ℕ) (hu : u ∈ c.bins) (g : ℂ) (hg : ‖g‖ = 1) (d : Fin 6 → ℝ)
    (hd : (∑ i, d i^2) ≤ (29/6 : ℝ)/192^2) :
    InPublishedLabel c.index (fun i => g * phasor (phase u i + d i)) := by
  obtain ⟨h, k, μ, hw, _, hr⟩ := c.wrap ok u hu
  have lengthD : Real.sqrt (∑ i, d i^2) ≤ Real.sqrt (29/6 : ℝ)/192 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rwa [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29/6)]
  refine ⟨g * phasor μ, fun i => h i + d i, ?_, ?_, ?_⟩
  · rw [norm_mul, hg, one_mul]
    exact Complex.norm_exp_I_mul_ofReal _
  · exact (length_add h d).trans ((add_le_add le_rfl lengthD).trans hr)
  · intro i
    have eqn : phase u i + d i =
        (μ + (clusterMidpoint (TaoWideGraph.centre c.index) i + (h i+d i))) + k i := by
      rw [← center_matches c aligned i]
      linarith [hw i]
    change g * phasor (phase u i + d i) = (g * phasor μ) *
      phasor (clusterMidpoint (TaoWideGraph.centre c.index) i + (h i + d i))
    rw [eqn, phasor_add _ (k i), phasor_int, mul_one, phasor_add μ _, mul_assoc]

run_cmd
  for ax in (← Lean.collectAxioms ``retained_mem) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in actual Tao terminal membership: {ax}"

end QatlibOpenQuestions.MUB6.TaoLinearEdge
