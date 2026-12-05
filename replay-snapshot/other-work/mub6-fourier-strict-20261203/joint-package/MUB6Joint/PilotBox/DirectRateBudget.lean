import MUB6Joint.PilotBox.QuadraticScalars

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 16000

namespace MUB6Joint.PilotBox.DirectRateBudget
open QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- The normal Jacobian rate from the projected predictor and the direct phase divided difference. -/
def rate (b : QuadraticNumeric.Entry) (mixed second : ℚ) : ℚ :=
  let x := (1 + 1/10^10 : ℚ)
  let q := x*b.z
  let s := (1 + 1/10^8 : ℚ) + b.r*q
  let third := 16*x*(7*s^3 + 15*s*q)
  1/2048 + mixed*b.r + second*b.r^2/2 + third*b.r^3/6 + 56*x^2*b.tau

/-- Use the directly estimated rate in the same published parameter ball and phase-error budget. -/
def update (b : QuadraticNumeric.Entry) (mixed second : ℚ) : QuadraticNumeric.Entry :=
  {b with rate := rate b mixed second}

/-- The revised scalar budget for the original seed 2346. -/
def check2346 : QuadraticNumeric.Entry :=
  update QuadraticNumeric.seed2346 (1378961/65536) (3352213/16384)

private theorem valid2346 : check2346.Valid := by
  unfold QuadraticNumeric.Entry.Valid
  decide +kernel

/-- The original seed 2346 satisfies the scalar condition with the direct normal rate. -/
theorem seed2346 : (QuadraticScalars.ofDirect check2346).passes = true ∧
    (QuadraticScalars.ofDirect check2346).r = Group00.seed2346.radius ∧
    (QuadraticScalars.ofDirect check2346).budget = Group00.seed2346.normal :=
  ⟨QuadraticScalars.passes _ valid2346,rfl,rfl⟩

#print axioms seed2346

/-- The revised scalar budget for the original seed 2569. -/
def check2569 : QuadraticNumeric.Entry :=
  update QuadraticNumeric.seed2569 (1206481/65536) (2567815/16384)

private theorem valid2569 : check2569.Valid := by
  unfold QuadraticNumeric.Entry.Valid
  decide +kernel

/-- The original seed 2569 satisfies the scalar condition with the direct normal rate. -/
theorem seed2569 : (QuadraticScalars.ofDirect check2569).passes = true ∧
    (QuadraticScalars.ofDirect check2569).r = Group00.seed2569.radius ∧
    (QuadraticScalars.ofDirect check2569).budget = Group00.seed2569.normal :=
  ⟨QuadraticScalars.passes _ valid2569,rfl,rfl⟩

#print axioms seed2569

/-- The revised scalar budget for the original seed 2598. -/
def check2598 : QuadraticNumeric.Entry :=
  update QuadraticNumeric.seed2598 (1088113/65536) (4190577/32768)

private theorem valid2598 : check2598.Valid := by
  unfold QuadraticNumeric.Entry.Valid
  decide +kernel

/-- The original seed 2598 satisfies the scalar condition with the direct normal rate. -/
theorem seed2598 : (QuadraticScalars.ofDirect check2598).passes = true ∧
    (QuadraticScalars.ofDirect check2598).r = Group00.seed2598.radius ∧
    (QuadraticScalars.ofDirect check2598).budget = Group00.seed2598.normal :=
  ⟨QuadraticScalars.passes _ valid2598,rfl,rfl⟩

#print axioms seed2598

/-- The revised scalar budget for the original seed 2634. -/
def check2634 : QuadraticNumeric.Entry :=
  update QuadraticNumeric.seed2634 (1457715/65536) (13513261/65536)

private theorem valid2634 : check2634.Valid := by
  unfold QuadraticNumeric.Entry.Valid
  decide +kernel

/-- The original seed 2634 satisfies the scalar condition with the direct normal rate. -/
theorem seed2634 : (QuadraticScalars.ofDirect check2634).passes = true ∧
    (QuadraticScalars.ofDirect check2634).r = Group00.seed2634.radius ∧
    (QuadraticScalars.ofDirect check2634).budget = Group00.seed2634.normal :=
  ⟨QuadraticScalars.passes _ valid2634,rfl,rfl⟩

#print axioms seed2634

run_cmd do
  for decl in [``seed2346, ``seed2569, ``seed2598, ``seed2634] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.DirectRateBudget
