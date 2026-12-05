module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasActualCenterBlocks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Entrywise Gram weight perturbation in the published first cubic tensor
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed0
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0

theorem midpoint_entry_error (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε) (i k : Fin 6) :
    ‖actualH h v i k-centerValue i k‖ ≤ 1/100000 := by
  have b := all_entries h v hh hv i k
  have re : |(actualH h v i k).re-(centerValue i k).re| ≤ (((1/2^18:ℚ):ℝ)) := b.1
  have im : |(actualH h v i k).im-(centerValue i k).im| ≤ (((1/2^18:ℚ):ℝ)) := b.2
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  exact (add_le_add re im).trans (by norm_num)

/-- This compares the exact complex weight before any choice of a real phase lift. -/
theorem midpoint_weight_error (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε)
    (unit : ∀ i k, ‖actualH h v i k‖=1) (i l k : Fin 6) :
    ‖actualH h v i k*star (actualH h v l k) - centerValue i k*star (centerValue l k)‖ ≤ 1/40000 := by
  let a := actualH h v i k
  let b := actualH h v l k
  let c := centerValue i k
  let d := centerValue l k
  have ca : ‖a-c‖ ≤ 1/100000 := midpoint_entry_error h v hh hv i k
  have cb : ‖b-d‖ ≤ 1/100000 := midpoint_entry_error h v hh hv l k
  have sz : ‖c‖ ≤ 1+1/100000 := by
    have u := norm_sub_le a (a-c)
    rw [sub_sub_cancel,unit i k] at u
    exact u.trans (add_le_add (le_refl _) ca)
  change ‖a*star b-c*star d‖ ≤ _
  rw [show a*star b-c*star d=(a-c)*star b+c*star (b-d) by rw [star_sub]; ring]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_star,show ‖b‖=1 from unit l k,mul_one]
  exact (add_le_add ca (mul_le_mul sz cb (norm_nonneg _) (by norm_num))).trans (by norm_num)

#print axioms midpoint_weight_error
run_cmd do
  for ax in ← Lean.collectAxioms ``midpoint_weight_error do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed0
