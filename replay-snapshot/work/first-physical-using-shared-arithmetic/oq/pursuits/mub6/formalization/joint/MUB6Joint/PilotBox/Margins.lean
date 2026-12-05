import MUB6Joint.Mixed.Group00FrameBound
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.Group00Scalars
open QatlibOpenQuestions.MUB6.SeedAtlas
open WholeBall QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Allocate part of the unused stored-envelope margin to a 36-entry center lift and the tangent frame. -/
def calibrated (b : Bounds) : Bounds := { b with gapP := 1/2^18, gapU := 1/1024 }

private theorem margin {b : Bounds} (original : b.passes = true)
    (slack : (calibrated b).error < b.budget) : (calibrated b).passes = true := by
  rw [Bounds.passes, decide_eq_true_eq] at original ⊢
  exact ⟨original.1,original.2.1,original.2.2.1,original.2.2.2.1,original.2.2.2.2.1,slack⟩

/-- The original normal budget and radius of seed 2346 admit these outward center and tangent errors. -/
theorem margin2346 : (calibrated bound2346).passes = true ∧
    (calibrated bound2346).r = Group00.seed2346.radius ∧
    (calibrated bound2346).budget = Group00.seed2346.normal :=
  ⟨margin checked2346.1 (by norm_num [calibrated, Bounds.error, Bounds.direct, bound2346]),
    checked2346.2.1, checked2346.2.2⟩

/-- The original normal budget and radius of seed 2569 admit these outward center and tangent errors. -/
theorem margin2569 : (calibrated bound2569).passes = true ∧
    (calibrated bound2569).r = Group00.seed2569.radius ∧
    (calibrated bound2569).budget = Group00.seed2569.normal :=
  ⟨margin checked2569.1 (by norm_num [calibrated, Bounds.error, Bounds.direct, bound2569]),
    checked2569.2.1, checked2569.2.2⟩

/-- The original normal budget and radius of seed 2598 admit these outward center and tangent errors. -/
theorem margin2598 : (calibrated bound2598).passes = true ∧
    (calibrated bound2598).r = Group00.seed2598.radius ∧
    (calibrated bound2598).budget = Group00.seed2598.normal :=
  ⟨margin checked2598.1 (by norm_num [calibrated, Bounds.error, Bounds.direct, bound2598]),
    checked2598.2.1, checked2598.2.2⟩

/-- The original normal budget and radius of seed 2634 admit these outward center and tangent errors. -/
theorem margin2634 : (calibrated bound2634).passes = true ∧
    (calibrated bound2634).r = Group00.seed2634.radius ∧
    (calibrated bound2634).budget = Group00.seed2634.normal :=
  ⟨margin checked2634.1 (by norm_num [calibrated, Bounds.error, Bounds.direct, bound2634]),
    checked2634.2.1, checked2634.2.2⟩

#print axioms margin2346
#print axioms margin2569
#print axioms margin2598
#print axioms margin2634
run_cmd do
  for decl in #[``margin2346, ``margin2569, ``margin2598, ``margin2634] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.Group00Scalars
