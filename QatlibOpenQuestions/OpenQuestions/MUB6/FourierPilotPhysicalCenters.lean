module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PublishedFlat.SourceGerm
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2346
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2569
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2598
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2634
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

/-! Complete both prescribed side roots at each of the four original Fourier seed centers.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FourierPilot

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide
open Center Orientation SideGram Neighborhood
open PublishedFlat.Physical (all_entries forced_flat_of_sides whole)
open SideGerm (Parameter)

/-- All entries have unit modulus, and the rows and columns are orthogonal with squared norm six. -/
def Physical (H : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  (∀ i j, ‖H i j‖ = 1) ∧ H * Hᴴ = (6 : ℂ) • 1 ∧ Hᴴ * H = (6 : ℂ) • 1

/-- The forced fourth block of two opposite, nonsingular side solutions completes their actual matrix. -/
theorem complete_roots {θ : Parameter} {h v : Space}
    (he : equations θ h = 0) (ve : equations (transposeSeed θ) v = 0)
    (hd : (B h).det ≠ 0) (vd : (B v).det ≠ 0)
    (hs : 0 < (signature (B h)).im) (vs : (signature (B v)).im < 0) :
    Physical (whole θ h v) := by
  have dc : (C v).det ≠ 0 := by simpa only [C, Matrix.det_transpose] using vd
  exact ⟨all_entries θ h v (forced_flat_of_sides θ h v he ve hs vs hd dc),
    ForcedCompletion.joined_gram _ _ _ (eq_sub_of_add_eq (horizontal_gram he))
      (eq_sub_of_add_eq (vertical_gram ve)) (isUnit_iff_ne_zero.mpr hd) (isUnit_iff_ne_zero.mpr dc)⟩

/-- A physical completion through the exact horizontal and vertical boxes of a published center. -/
def AtCenter (a b : Side) (θ : Fin 4 → ℚ) (c d : Fin 6 → ℚ) : Prop :=
  ∃ h v : Space, h ∈ closedBall (rationalPoint c) a.ε ∧ v ∈ closedBall (rationalPoint d) b.ε ∧
    equations (rationalPoint θ) h = 0 ∧ equations (transposeSeed (rationalPoint θ)) v = 0 ∧
    0 < (signature (B h)).im ∧ (signature (B v)).im < 0 ∧ Physical (whole (rationalPoint θ) h v)

private theorem at_center {a b : Side} {θ θ' : Fin 4 → ℚ} {c d : Fin 6 → ℚ}
    (order : transposeSeed (rationalPoint θ) = rationalPoint θ')
    (hr : ∃ h, h ∈ closedBall (rationalPoint c) a.ε ∧ equations (rationalPoint θ) h = 0 ∧
      (B h).det ≠ 0 ∧ 0 < (signature (B h)).im)
    (vr : ∃ v, v ∈ closedBall (rationalPoint d) b.ε ∧ equations (rationalPoint θ') v = 0 ∧
      (B v).det ≠ 0 ∧ (signature (B v)).im < 0) : AtCenter a b θ c d := by
  obtain ⟨h, hm, he, hd, hs⟩ := hr
  obtain ⟨v, vm, ve, vd, vs⟩ := vr
  rw [← order] at ve
  exact ⟨h, v, hm, vm, he, ve, hs, vs, complete_roots he ve hd vd hs vs⟩

section
open Trig.Record2346

/-- The two published roots at seed 2346 give an entrywise flat six-by-six physical matrix on its original corner. -/
theorem center2346 : AtCenter horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  at_center (θ' := verticalTheta) (by funext i; fin_cases i <;> rfl)
    horizontal_oriented_root.exists vertical_oriented_root.exists

end

section
open Trig.Record2569

/-- The two published roots at seed 2569 give an entrywise flat six-by-six physical matrix on its original corner. -/
theorem center2569 : AtCenter horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  at_center (θ' := verticalTheta) (by funext i; fin_cases i <;> rfl)
    horizontal_oriented_root.exists vertical_oriented_root.exists

end

section
open Trig.Record2598

/-- The two published roots at seed 2598 give an entrywise flat six-by-six physical matrix on its original corner. -/
theorem center2598 : AtCenter horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  at_center (θ' := verticalTheta) (by funext i; fin_cases i <;> rfl)
    horizontal_oriented_root.exists vertical_oriented_root.exists

end

section
open Trig.Record2634

/-- The two published roots at seed 2634 give an entrywise flat six-by-six physical matrix on its original corner. -/
theorem center2634 : AtCenter horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  at_center (θ' := verticalTheta) (by funext i; fin_cases i <;> rfl)
    horizontal_oriented_root.exists vertical_oriented_root.exists

end

#print axioms center2346
#print axioms center2569
#print axioms center2598
#print axioms center2634
run_cmd do
  for decl in #[``center2346, ``center2569, ``center2598, ``center2634] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FourierPilot
