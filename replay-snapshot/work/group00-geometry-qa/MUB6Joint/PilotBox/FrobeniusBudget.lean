import MUB6Joint.PilotBox.QuadraticNumeric

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 16000

namespace MUB6Joint.PilotBox.FrobeniusBudget
open QuadraticNumeric

/-- Re-evaluate the measured jets at the original parameter and normal radii. -/
def update (b : Entry) (r2 r3 r4 j1 j2 : ℚ) : Entry :=
  let x := (1+1/10^10 : ℚ)
  let q := x*b.z
  let s := (1+1/10^8 : ℚ) + b.r*q
  let rate := 1/2048 + j1*b.r + j2*b.r^2/2 + 16*x*(7*s^3+15*s*q)*b.r^3/6 + 56*x^2*b.tau
  let residual := (1/65536)*b.r + r2*b.r^2/2 + r3*b.r^3/6 + r4*b.r^4/24 +
    16*(70*s^3*q+10*s^5+75*q^2*s)*b.r^5/120
  { b with rate := rate, residual := residual }

/-- The Frobenius estimates at the original radius and phase error for seed 2346. -/
def seed2346 : Entry := update QuadraticNumeric.seed2346 (3/65536) (6490425/16384) (10069105/32768) (1387377/65536) (1681855/8192)

/-- The original seed 2346 satisfies the closed-ball scalar contraction and phase budget. -/
theorem checked2346 : seed2346.Valid := by
  unfold Entry.Valid
  decide +kernel

#print axioms checked2346

/-- The Frobenius estimates at the original radius and phase error for seed 2569. -/
def seed2569 : Entry := update QuadraticNumeric.seed2569 (3/65536) (9931601/32768) (15397607/65536) (608041/32768) (10317379/65536)

/-- The original seed 2569 satisfies the closed-ball scalar contraction and phase budget. -/
theorem checked2569 : seed2569.Valid := by
  unfold Entry.Valid
  decide +kernel

#print axioms checked2569

/-- The Frobenius estimates at the original radius and phase error for seed 2598. -/
def seed2598 : Entry := update QuadraticNumeric.seed2598 (1/32768) (16195375/65536) (196793/1024) (1098777/65536) (8427647/65536)

/-- The original seed 2598 satisfies the closed-ball scalar contraction and phase budget. -/
theorem checked2598 : seed2598.Valid := by
  unfold Entry.Valid
  decide +kernel

#print axioms checked2598

/-- The Frobenius estimates at the original radius and phase error for seed 2634. -/
def seed2634 : Entry := update QuadraticNumeric.seed2634 (3/65536) (27836545/65536) (24042005/65536) (732797/32768) (1695811/8192)

/-- The original seed 2634 satisfies the closed-ball scalar contraction and phase budget. -/
theorem checked2634 : seed2634.Valid := by
  unfold Entry.Valid
  decide +kernel

#print axioms checked2634

run_cmd do
  for decl in [``checked2346, ``checked2569, ``checked2598, ``checked2634] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusBudget
