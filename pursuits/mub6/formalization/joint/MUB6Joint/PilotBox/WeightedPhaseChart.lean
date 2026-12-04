import MUB6Joint.PilotBox.WeightedNormal
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedChart
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.WeightedNormal
open Set Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramContinuation (CM Phase gram)
open MatchedChart (Weights Directions4 Hessian4 chart projectionWith)
open NormalBasis (normalColumn)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (Normal)
open PublishedProjection (RowConvention)

/-- The normal fixed-point map of the actual matched Gram chart at a parameter point. -/
noncomputable def correction_step (conv : RowConvention) (w : Weights) (q : Phase)
    (u : Directions4) (b : Hessian4) (p : Parameters) (z : Normal) : Normal :=
  z - projectionWith conv w q u b (p, z)

/-- A physical matched phase with the specified chart coordinates satisfies
the weighted normal bound once the derivatives of its projected Gram map are bounded. -/
theorem chart_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (conv : RowConvention) (w : Weights) (q : Phase) (u : Directions4) (b : Hessian4)
    (p : Parameters) (z : Normal) (C : Normal →L[ℝ] E)
    (gram_eq : gram (chart q u b p z) = (6 : ℂ) • (1 : CM))
    (g h k : ℝ → E) (tau j0 j1 j2 j3 : ℝ)
    (df : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => C (correction_step conv w q u b p (s • z))) (g t) t)
    (dg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (h t) t)
    (dh : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (k t) t)
    (f0 : ‖C (correction_step conv w q u b p 0)‖ ≤ j0)
    (g0 : ‖g 0‖ ≤ j1 * tau) (h0 : ‖h 0‖ ≤ j2 * tau ^ 2)
    (k_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖k t‖ ≤ j3 * tau ^ 3) :
    ‖C z‖ ≤ j0 + j1 * tau + j2 * tau ^ 2 / 2 + j3 * tau ^ 3 / 6 := by
  have zero : projectionWith conv w q u b (p, z) = 0 :=
    conv.physical_zero w q u b normalColumn (p, z) gram_eq
  have fixed : correction_step conv w q u b p z = z := by
    rw [correction_step, zero, sub_zero]
  exact fixed_bound (correction_step conv w q u b p) C z fixed g h k tau j0 j1 j2 j3
    df dg dh f0 g0 h0 k_bound

#print axioms chart_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``chart_bound do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.WeightedNormal
