"""Bind the cheaper projected norm constants to the unchanged published budgets."""

import json

from continue_proofs_dec03 import t
from stage_remaining_group00_spectral_boxes import PILOT, quad

prefix = """import MUB6Joint.PilotBox.QuadraticNumeric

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
"""


def emit():
    old = json.loads(quad.RECEIPT.read_bytes())["seeds"]
    rows = json.loads((t/"group00-combined-frobenius-box-probe.json").read_bytes())
    checks = []
    declarations = []
    for key, row in rows.items():
        upper = row["frobenius_bounds"]
        second = old[key]["projected_jet_norm_upper"][1]
        third, fourth, mixed, jac = (upper[k] for k in
            ("cubic_residual", "quartic_residual", "mixed_derivative", "quadratic_derivative"))
        declarations.append(f"""
/-- The Frobenius estimates at the original radius and phase error for seed {key}. -/
def seed{key} : Entry := update QuadraticNumeric.seed{key} ({second}) ({third}) ({fourth}) ({mixed}) ({jac})

/-- The original seed {key} satisfies the closed-ball scalar contraction and phase budget. -/
theorem checked{key} : seed{key}.Valid := by
  unfold Entry.Valid
  decide +kernel

#print axioms checked{key}
""")
        checks.append(f"``checked{key}")
    names = ", ".join(checks)
    code = prefix + "".join(declarations) + f"""
run_cmd do
  for decl in [{names}] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"

end MUB6Joint.PilotBox.FrobeniusBudget
"""
    target = PILOT/"FrobeniusBudget.lean"
    if target.is_file():
        assert target.read_text() == code
    else:
        target.write_text(code)


if __name__ == "__main__":
    emit()
