"""Emit kernel-facing integer data for a projected tensor's interval and Gram complement."""
from fractions import Fraction
from math import lcm
from pathlib import Path
import json
import sys

def matrix(name, rows):
    cols = len(rows[0])
    assert all(len(row) == cols for row in rows)
    data = ",\n  ".join("#[" + ", ".join(map(str, row)) + "]" for row in rows)
    return f"""
private def {name}Data : Array (Array Int) := #[
  {data}]

/-- Rows of the certified integer {name} matrix, in the original tensor order. -/
def {name} : Matrix (Fin 21) (Fin {cols}) ℤ :=
  Matrix.of fun i j => (({name}Data[i.val]?).getD #[])[j.val]?.getD 0
"""

def num(q):
    x = Fraction(q)
    return f"({x.numerator} / {x.denominator})"

def emit(w, name):
    m = w["midpoint_numerators"]
    radii = w["box_width_numerators"]
    assert len(m) == len(radii) == w["column_count"]
    mid_scale = w["midpoint_scale"]
    complement_scale = w["factor_scale"]
    target = Fraction(w["defect_center"])
    epsilon = Fraction(w["entry_bound"])
    midpoint = Fraction(w["midpoint_upper"])
    dev = Fraction(w["full_box_upper"]) - midpoint
    scale = lcm(mid_scale, complement_scale, target.denominator)
    center = int(target * scale)
    allowance = int(epsilon * scale**2)
    z = [[x * (scale//mid_scale) for x in row] for row in zip(*m, strict=True)]
    f = [[x * (scale//complement_scale) for x in row] for row in w["factor_rows"]]
    widths = [list(row) for row in zip(*radii, strict=True)]
    for i in range(21):
        for j in range(21):
            gram = sum(x*y for x,y in zip(z[i], z[j], strict=True))
            gram += sum(x*y for x,y in zip(f[i], f[j], strict=True))
            assert abs(gram - (center**2 if i == j else 0)) <= allowance
    assert Fraction(center, scale)**2 + 21*Fraction(allowance, scale**2) <= midpoint**2
    assert Fraction(sum(x*x for row in widths for x in row), mid_scale**2) <= dev**2
    return f"""import MUB6Joint.PilotBox.SpectralBox
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.{name}
open SpectralFactor SpectralBox Matrix

/-- Common scale of the integer midpoint, complement factor, and Gram target. -/
def scale : ℤ := {scale}

/-- Scale of the exact outward radii of the tensor entries. -/
def widthScale : ℤ := {mid_scale}

/-- Common diagonal target of the Gram complement. -/
def center : ℤ := {center}

/-- Certified entrywise allowance for the integer Gram defect. -/
def allowance : ℕ := {allowance}

{matrix("midpoint", z)}
{matrix("complement", f)}
{matrix("width", widths)}
/-- Every entry of the integer Gram defect lies within the stated allowance. -/
theorem defect_le : ∀ i j : Fin 21, (defect midpoint complement center i j).natAbs ≤ allowance := by
  intro i
  fin_cases i <;> decide +kernel

/-- Compare the rational midpoint, defect allowance, and spectral cap. -/
theorem margin_le : ((center : ℚ) / (scale : ℚ))^2 +
    21 * ((allowance : ℚ) / (scale : ℚ)^2) ≤ {num(midpoint)}^2 := by
  decide +kernel

/-- Sum the exact squared entry bounds for the perturbation. -/
theorem mass_le : ((∑ i, ∑ j, (width i j)^2 : ℤ) : ℚ) / (widthScale : ℚ)^2 ≤ {num(dev)}^2 := by
  decide +kernel

/-- Every real matrix in this integer box has the certified operator norm. -/
theorem operator_bound (a : Matrix (Fin 21) (Fin {len(m)}) ℝ)
    (inBox : ∀ i j, |a i j - scaled scale midpoint i j| ≤ (width i j : ℝ) / (widthScale : ℝ))
    (x : EuclideanSpace ℝ (Fin {len(m)})) :
    ‖Matrix.toEuclideanLin a x‖ ≤ ({num(midpoint)} + {num(dev)} : ℝ) * ‖x‖ := by
  have h := operator_le a midpoint complement width scale widthScale center allowance
    (by decide +kernel) (by decide +kernel) {num(midpoint)} {num(dev)}
    (by decide +kernel) (by decide +kernel) defect_le margin_le inBox mass_le x
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using h

#print axioms operator_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``operator_bound do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

end MUB6Joint.PilotBox.{name}
"""

if __name__ == "__main__":
    path, label, target = sys.argv[1:]
    entry = json.loads(Path(path).read_bytes())["tensors"][label]
    out = Path(target)
    with out.open("x") as dst:
        dst.write(emit(entry, out.stem))
