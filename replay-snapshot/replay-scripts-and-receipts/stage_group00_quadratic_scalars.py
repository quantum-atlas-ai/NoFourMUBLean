"""Emit Lean statements of the exact scalar bounds for the quadratic replay."""

from fractions import Fraction as Q
import json
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
p = Path(sys.argv[2])
source = Path(sys.argv[3])
row = json.loads(p.read_bytes())
records = row["seeds"] if "seeds" in row else row
assert tuple(map(int, records)) == (2346, 2569, 2598, 2634)
target = root / "MUB6Joint/PilotBox/QuadraticScalars.lean"


def lit(x):
    x = Q(x)
    return f"({x.numerator}/{x.denominator})"


code = """import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasWholeBall
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.QuadraticScalars
open QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Encode directly proved Jacobian and residual bounds in the whole-ball interface. -/
def ofDirect (r budget tau z rate residual : ℚ) : Bounds where
  r := r
  budget := budget
  tau := tau
  u := 1 + 1/10^8
  x := 1 + 1/10^10
  beta := (1 + 1/10^10) * z
  c := rate/r
  d := 0
  l3 := 0
  a2 := 0
  l3a := 0
  t3 := 6*residual/r^3
  t4 := 0
  l5 := 0
  gapP := 1/2^18
  gapU := 1/2^30
"""
audits = []
for idx, data in records.items():
    path = source / "Mixed/WholeBallBudgets" / f"Seed{idx}.lean"
    original = path.read_text()
    def parse(name):
        matched = re.search(rf"^  {name} := \((\d+)/(\d+)\)", original, re.M)
        return Q(*map(int, matched.groups()))
    r, budget = parse("r"), parse("budget")
    assert Q(data["projected_self_mapping_margin"]) > 0 and Q(data["phase_margin"]) > 0
    tau = data["tau"]
    normal = data["normal_quadratic_norm_upper"]
    rate, residual = data["rate_upper"], data["residual_upper"]
    code += f"""
/-- Scalar contraction budget for the direct quadratic predictor at released seed {idx}. -/
def seed{idx} : Bounds := ofDirect {lit(r)} {lit(budget)} {lit(tau)}
  {lit(normal)} {lit(rate)} {lit(residual)}

/-- The predictor uses the complete released radius and the original phase error budget. -/
theorem passes{idx} : seed{idx}.passes = true ∧
    seed{idx}.r = Group00.seed{idx}.radius ∧ seed{idx}.budget = Group00.seed{idx}.normal := by
  decide +kernel

/-- The checked scalar budget exposes the directly verified estimates. -/
theorem direct{idx} : seed{idx}.rate = {lit(rate)} ∧ seed{idx}.residual = {lit(residual)} := by
  decide +kernel
"""
    audits.extend([f"``passes{idx}", f"``direct{idx}"])
audit_list = ", ".join(audits)
code += f"""
run_cmd do
  for nm in [{audit_list}] do
    for ax in ← Lean.collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"

end MUB6Joint.PilotBox.QuadraticScalars
"""
target.write_text(code)
print(target)
