import MUB6Joint.Mixed.LeadingCorner
import MUB6Joint.Mixed.PhysicalAffineCap
import MUB6Joint.Mixed.PilotLinearT1Seed2569
import MUB6Joint.Mixed.PilotLinearT1Seed2634
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2569.Tables
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2634.Tables
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 30000

namespace NoFourMUBs.SeedAtlas.Mixed.LeadingTransfers
open Matrix Hadamard6 NoFourMUBs.Step2 LeadingCorner
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas (Cap)
open MUB6Joint.MixedFourier.AffineCaps

/-- Evaluate an atlas chart in its unnormalized physical parameter coordinates. -/
noncomputable def angles (center : Fin 4 → ℚ) (frame : Fin 4 → Fin 4 → ℚ)
    (w : Fin 4 → ℝ) : Fin 4 → ℝ := fun i => (center i : ℝ) + ∑ j, (frame i j : ℝ) * w j

/-- Apply the exact change of corner to the affine source chart. -/
theorem angles_map (source : RationalChart) (C : Fin 4 → Fin 4 → ℚ)
    (center : Fin 4 → ℚ) (frame : Fin 4 → Fin 4 → ℚ)
    (hc : ∀ i, source.center i = ∑ k, C i k * center k)
    (hf : ∀ i j, source.frame i j = ∑ k, C i k * frame k j)
    (w : Fin 4 → ℝ) (i : Fin 4) :
    angles source.center source.frame w i = ∑ k, (C i k : ℝ) * angles center frame w k := by
  simp only [angles, hc, hf, Rat.cast_sum, Rat.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The checked affine cap conditions imply an interior parameter for the true
complex leading block, including the winding for the original target. -/
theorem corner_block {a : ChartedEntry} (valid : a.Valid) {cap : Cap}
    (named : NamesCap a cap) {w : Fin 4 → ℝ} (sphere : wnorm w = (a.sourceChart.radius : ℝ))
    (hit : cap.Hits (a.sourceChart.radius : ℝ) w)
    {K : Mat6} {θ : Fin 4 → ℝ} (matches_seed : leadingBlock K = seedCorner (seedOf θ))
    (k : Fin 4) (r c : Equiv.Perm I3)
    (source_read : angles a.sourceChart.center a.sourceChart.frame w =
      cornerTheta (gphase k (phaseSeed θ)) (blockPerm r) (blockPerm c)) :
    ∃ v : Fin 4 → ℝ, wnorm v < (a.targetChart.radius : ℝ) ∧
      leadingBlock (cornerMat k (blockPerm r) (blockPerm c) K) =
        seedCorner (seedOf (angles a.targetChart.center a.targetChart.frame v)) := by
  obtain ⟨v, inside, hpoint⟩ := physical_interior valid named sphere hit
  refine ⟨v, inside, ?_⟩
  have wound : angles a.targetChart.center a.targetChart.frame v =
      angles a.sourceChart.center a.sourceChart.frame w +
        (2 * Real.pi) • fun i => (a.winding i : ℝ) := by
    funext i
    exact hpoint i
  rw [wound, seedOf_add_winding, source_read]
  exact read_corner matches_seed k r c

private def rows : Equiv.Perm I3 := Equiv.swap 0 1
private def cols2569 : Equiv.Perm I3 := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
private def cols2634 : Equiv.Perm I3 := Equiv.swap 0 2

section Seed2569
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Seed2569Cap5
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.LinearShard2569to2570
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2569 (caps)

private theorem reading2569 (θ : Fin 4 → ℝ) (i : Fin 4) :
    cornerTheta (gphase 0 (phaseSeed θ)) (blockPerm rows) (blockPerm cols2569) i =
      ∑ k, (cornerMap i k : ℝ) * θ k := by
  fin_cases i <;>
    norm_num [cornerTheta, cornerD, gphase, phaseSeed, blockPerm, rows, cols2569,
      Equiv.swap_apply_def, cornerMap, Fin.sum_univ_four] <;> ring

/-- The original leading-corner cap 5 at seed 2569 reaches the strict interior of
seed 2695 with the correct side signs. -/
theorem cap2569 {K : Mat6} {w : Fin 4 → ℝ}
    (hK : Hadamard6.IsHadamard K)
    (sphere : wnorm w = (row2569cap5.sourceChart.radius : ℝ))
    (hit : (caps 5).Hits (row2569cap5.sourceChart.radius : ℝ) w)
    (strict : 0 < seedR (seedOf (angles originalCenter originalFrame w)))
    (matched : MatchedO 1 (seedOf (angles originalCenter originalFrame w)) K) :
    let L := cornerMat 0 (blockPerm rows) (blockPerm cols2569) K
    (∃ v : Fin 4 → ℝ, wnorm v < (row2569cap5.targetChart.radius : ℝ) ∧
      leadingBlock L = seedCorner (seedOf (angles row2569cap5.targetChart.center row2569cap5.targetChart.frame v))) ∧
    0 < osgn 1 * (psi (rightBlock L)).im ∧ 0 < -osgn 1 * (psi (lowerBlock L)).im := by
  have named : NamesCap row2569cap5 (caps 5) := by unfold NamesCap; decide +kernel
  have coords : angles row2569cap5.sourceChart.center row2569cap5.sourceChart.frame w =
      cornerTheta (gphase 0 (phaseSeed (angles originalCenter originalFrame w)))
        (blockPerm rows) (blockPerm cols2569) := by
    funext i
    exact (angles_map row2569cap5.sourceChart cornerMap originalCenter originalFrame
      corner_coeffs.1 corner_coeffs.2 w i).trans (reading2569 _ i).symm
  exact ⟨corner_block row2569cap5_valid named sphere hit matched.2.1 _ _ _ coords,
    id_signs hK strict matched rows cols2569⟩
end Seed2569

section Seed2634
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Seed2634Cap35
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.LinearShard2634to2635
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2634 (caps)

private theorem reading2634 (θ : Fin 4 → ℝ) (i : Fin 4) :
    cornerTheta (gphase 3 (phaseSeed θ)) (blockPerm rows) (blockPerm cols2634) i =
      ∑ k, (cornerMap i k : ℝ) * θ k := by
  fin_cases i <;>
    norm_num [cornerTheta, cornerD, gphase, phaseSeed, blockPerm, rows, cols2634,
      Equiv.swap_apply_def, cornerMap, Fin.sum_univ_four] <;> ring

/-- The original adjoint leading-corner cap 35 at seed 2634 reaches the strict
interior of seed 2678 with the correct side signs. -/
theorem cap2634 {K : Mat6} {w : Fin 4 → ℝ}
    (hK : Hadamard6.IsHadamard K)
    (sphere : wnorm w = (row2634cap35.sourceChart.radius : ℝ))
    (hit : (caps 35).Hits (row2634cap35.sourceChart.radius : ℝ) w)
    (strict : 0 < seedR (seedOf (angles originalCenter originalFrame w)))
    (matched : MatchedO 1 (seedOf (angles originalCenter originalFrame w)) K) :
    let L := cornerMat 3 (blockPerm rows) (blockPerm cols2634) K
    (∃ v : Fin 4 → ℝ, wnorm v < (row2634cap35.targetChart.radius : ℝ) ∧
      leadingBlock L = seedCorner (seedOf (angles row2634cap35.targetChart.center row2634cap35.targetChart.frame v))) ∧
    0 < osgn 1 * (psi (rightBlock L)).im ∧ 0 < -osgn 1 * (psi (lowerBlock L)).im := by
  have named : NamesCap row2634cap35 (caps 35) := by unfold NamesCap; decide +kernel
  have coords : angles row2634cap35.sourceChart.center row2634cap35.sourceChart.frame w =
      cornerTheta (gphase 3 (phaseSeed (angles originalCenter originalFrame w)))
        (blockPerm rows) (blockPerm cols2634) := by
    funext i
    exact (angles_map row2634cap35.sourceChart cornerMap originalCenter originalFrame
      corner_coeffs.1 corner_coeffs.2 w i).trans (reading2634 _ i).symm
  exact ⟨corner_block row2634cap35_valid named sphere hit matched.2.1 _ _ _ coords,
    adjoint_signs hK strict matched rows cols2634⟩
end Seed2634

#print axioms cap2569
#print axioms cap2634
run_cmd do
  for decl in [``cap2569, ``cap2634] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end NoFourMUBs.SeedAtlas.Mixed.LeadingTransfers
