import KernelAtlas.Seed1Check.PhysicalPairs.Stage
import KernelAtlas.Tangent2S
import NoFourMUBs.StageC.Cert
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas
open Hadamard6 NoFourMUBs NoFourMUBs.StageC

def rPublished : ℚ := (3602879701896397 : ℚ) / 36028797018963968
def nPublished : ℚ := (4991031574980313 : ℚ) / 576460752303423488
def colPublished : ℚ := (20907627861556472673165784105263 : ℚ) / 324518553658426726783156020576256
def fullPublished : ℚ := (4407694544816827839667643193979 : ℚ) / 40564819207303340847894502572032

private theorem castPiLo : (piLo : ℝ) ≤ Real.pi := by
  have := Real.pi_gt_d20
  unfold piLo
  push_cast
  norm_num at this ⊢
  linarith

private theorem cycleRadius_le (a B : ℚ) (nonneg : 0 ≤ B) (h : a ≤ B * (2 * piLo)) :
    (a : ℝ) / (2 * Real.pi) ≤ (B : ℝ) := by
  have lo : (a : ℝ) ≤ (B : ℝ) * (2 * (piLo : ℝ)) := by exact_mod_cast h
  apply (div_le_iff₀ (show (0 : ℝ) < 2 * Real.pi by positivity)).mpr
  exact lo.trans (mul_le_mul_of_nonneg_left (by linarith [castPiLo]) (Rat.cast_nonneg.mpr nonneg))

/-- The four published seed 1 radii lie within the checked physical bounds. -/
theorem published_bounds :
    (rPublished : ℝ) / (2 * Real.pi) ≤ (tq2.rHbar : ℝ) ∧
    (nPublished : ℝ) / (2 * Real.pi) ≤ (tq2.nbar : ℝ) ∧
    (colPublished : ℝ) / (2 * Real.pi) ≤ (pq.rbar : ℝ) ∧
    (fullPublished : ℝ) / (2 * Real.pi) ≤ (pq.rFbar : ℝ) := by
  refine ⟨cycleRadius_le _ _ ?_ ?_, cycleRadius_le _ _ ?_ ?_,
    cycleRadius_le _ _ ?_ ?_, cycleRadius_le _ _ ?_ ?_⟩ <;> decide +kernel

/-- The ordinary rational constraints hold for the checked physical seed 1 inputs. -/
theorem parameters : ParOK cfg pq := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The rational 96-bit tangent coefficients dominate the analytic bounds at depths 0 through 3. -/
theorem tangentParameters : T2ParOK cfg pq t2cfg tq2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Conditional local exclusion for the original seed 1 ball: at the published radii
and the published leaf envelope, every admissible perturbation of the original operator
fails to be a quartet edge. The premises still owed are the phase-window cover at the
published radii, the seed 1 edge-table certificate, and the source operator bound. -/
theorem original_ball_excludes {L1 L2 L3 L4 L5 : List CT} {K : ℝ}
    (cover : ∀ β : I6 → ℝ, β j0 = 0 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
      Covered (Pmat tab.pq) (Tmat t2cfg.tc tq2) ((rPublished : ℝ) / (2 * Real.pi))
        ((nPublished : ℝ) / (2 * Real.pi)) ((colPublished : ℝ) / (2 * Real.pi))
        ((fullPublished : ℝ) / (2 * Real.pi)) cfg.W0 (leafL labs2) β)
    (table : tabB tab cfg pq L1 L2 L3 L4 L5 = true)
    (hK0 : 0 ≤ K) (hK : ∀ z, cnorm (Qop ((1 / (2 * Real.pi)) • Pmat tab.pq) z) ≤ K * cnorm z)
    (hKb : K ≤ pq.Kbar)
    {δ : RMat6} (hδ : Admissible (Tmat t2cfg.tc tq2) ((rPublished : ℝ) / (2 * Real.pi))
      ((nPublished : ℝ) / (2 * Real.pi)) ((colPublished : ℝ) / (2 * Real.pi))
      ((fullPublished : ℝ) / (2 * Real.pi)) δ) :
    ¬ QuartetEdge (E ((1 / (2 * Real.pi)) • Pmat tab.pq + δ)) :=
  (stage cover parameters tangentParameters table hK0 hK hKb
    published_bounds.2.2.1 published_bounds.2.2.2 published_bounds.1
    published_bounds.2.1).excludes hδ

#print axioms original_ball_excludes
run_cmd do
  for ax in ← Lean.collectAxioms ``original_ball_excludes do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
