import MUB6Joint.PilotBox.QuadraticNumeric
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasWholeBall
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.QuadraticScalars
open QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- View the direct estimates through the common whole-ball continuation interface. -/
def ofDirect (b : QuadraticNumeric.Entry) : Bounds where
  r := b.r
  budget := b.budget
  tau := b.tau
  u := 1 + 1/10^8
  x := 1 + 1/10^10
  beta := (1 + 1/10^10) * b.z
  c := b.rate / b.r
  d := 0
  l3 := 0
  a2 := 0
  l3a := 0
  t3 := 6 * b.residual / b.r^3
  t4 := 0
  l5 := 0
  gapP := 1/2^18
  gapU := 1/2^30

/-- The directly checked estimates are exactly the rate and residual of the encoded bounds. -/
theorem direct (b : QuadraticNumeric.Entry) (hr : b.r ≠ 0) :
    (ofDirect b).rate = b.rate ∧ (ofDirect b).residual = b.residual := by
  constructor
  · simp [Bounds.rate, ofDirect, hr]
  · simp only [Bounds.residual, ofDirect, zero_mul, zero_div, add_zero]
    field_simp

/-- Solve the scalar contract from the opaque rational check. -/
theorem passes (b : QuadraticNumeric.Entry) (ok : b.Valid) : (ofDirect b).passes = true := by
  obtain ⟨rp,tp,rt0,rt1,self,error⟩ := ok
  obtain ⟨rate,residual⟩ := direct b rp.ne'
  rw [Bounds.passes, decide_eq_true_eq, rate, residual]
  exact ⟨rp,tp,rt0,rt1,self,error⟩


/-- The directly estimated quadratic budget for the original seed 2346. -/
def seed2346 := ofDirect QuadraticNumeric.seed2346

/-- The scalar check uses the original radius and normal error budget of seed 2346. -/
theorem at_published2346 : seed2346.passes = true ∧
    seed2346.r = Group00.seed2346.radius ∧ seed2346.budget = Group00.seed2346.normal :=
  ⟨passes _ QuadraticNumeric.checked2346, rfl, rfl⟩

#print axioms at_published2346

/-- The directly estimated quadratic budget for the original seed 2569. -/
def seed2569 := ofDirect QuadraticNumeric.seed2569

/-- The scalar check uses the original radius and normal error budget of seed 2569. -/
theorem at_published2569 : seed2569.passes = true ∧
    seed2569.r = Group00.seed2569.radius ∧ seed2569.budget = Group00.seed2569.normal :=
  ⟨passes _ QuadraticNumeric.checked2569, rfl, rfl⟩

#print axioms at_published2569

/-- The directly estimated quadratic budget for the original seed 2598. -/
def seed2598 := ofDirect QuadraticNumeric.seed2598

/-- The scalar check uses the original radius and normal error budget of seed 2598. -/
theorem at_published2598 : seed2598.passes = true ∧
    seed2598.r = Group00.seed2598.radius ∧ seed2598.budget = Group00.seed2598.normal :=
  ⟨passes _ QuadraticNumeric.checked2598, rfl, rfl⟩

#print axioms at_published2598

/-- The directly estimated quadratic budget for the original seed 2634. -/
def seed2634 := ofDirect QuadraticNumeric.seed2634

/-- The scalar check uses the original radius and normal error budget of seed 2634. -/
theorem at_published2634 : seed2634.passes = true ∧
    seed2634.r = Group00.seed2634.radius ∧ seed2634.budget = Group00.seed2634.normal :=
  ⟨passes _ QuadraticNumeric.checked2634, rfl, rfl⟩

#print axioms at_published2634

run_cmd do
  for n in [``at_published2346, ``at_published2569, ``at_published2598, ``at_published2634] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.QuadraticScalars
