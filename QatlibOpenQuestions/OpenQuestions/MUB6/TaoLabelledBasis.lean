module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearEdgePhysical
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoWideGraph
import Lean.Util.CollectAxioms

/-!
# No orthogonal basis can be drawn from the 155 published Tao label balls
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoLinearEdge

open Qatlib.MUB.TaoGraph

/-- Finite-coordinate version of the original cycle-radius label, including
a free global phase. The displacement need not have mean zero. -/
def InPublishedLabel (a : Fin 155) (w : Fin 6 → ℂ) : Prop :=
  ∃ (g : ℂ) (x : Fin 6 → ℝ), ‖g‖ = 1 ∧
    Real.sqrt (∑ i, x i^2) ≤ actualLabelRadius a ∧
    ∀ i, w i = g * phasor (clusterMidpoint (TaoWideGraph.centre a) i + x i)

/-- This continuous exclusion uses just the original label centres and exact
radii. All candidate edges follow from the first-order perturbation bound. -/
theorem no_six_from_published_labels (w : Fin 6 → Fin 6 → ℂ)
    (hw : ∀ i, ∃ l : Fin 155, InPublishedLabel l (w i)) :
    ¬ ∀ i j, i ≠ j → ∑ t, star (w i t) * w j t = 0 := by
  choose label g x hg hx repr using hw
  intro orth
  apply TaoWideGraph.no_six_threshold_any label
  intro i j hij
  have hz : ∑ t, star (g i * phasor (clusterMidpoint (TaoWideGraph.centre (label i)) t + x i t)) *
      (g j * phasor (clusterMidpoint (TaoWideGraph.centre (label j)) t + x j t)) = 0 := by
    simpa only [repr] using orth i j hij
  have hp := orthogonal_labels (label i) (label j) _ _ (TaoWideGraph.centre_lt _)
    (x i) (x j) (g i) (g j) (hg i) (hg j) (hx i) (hx j) hz
  change 100 * ((∑ t, (TaoPhaseGrid.integerTable (TaoWideGraph.basisPhases (label i) (label j) t).val).1)^2 +
    (∑ t, (TaoPhaseGrid.integerTable (TaoWideGraph.basisPhases (label i) (label j) t).val).2)^2) ≤ _ at hp
  rwa [TaoWideGraph.basis_sum_re, TaoWideGraph.basis_sum_im] at hp

run_cmd
  for ax in (← Lean.collectAxioms ``no_six_from_published_labels) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the continuous Tao label obstruction: {ax}"

end QatlibOpenQuestions.MUB6.TaoLinearEdge
