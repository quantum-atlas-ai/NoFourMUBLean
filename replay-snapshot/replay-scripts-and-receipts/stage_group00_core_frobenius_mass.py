"""Factor integer Frobenius checks into imports that contain no geometric proof code."""

from fractions import Fraction
import json
import re

from continue_proofs_dec03 import t
from stage_remaining_group00_spectral_boxes import PILOT, NAMES
from stage_group00_frobenius_boxes import part


def array(source, field):
    data = part(source, f"private def {field}Data", "/-- Rows")
    rows = [[int(value) for value in row.split(", ")]
            for row in re.findall(r"#\[(-?\d[^\n\]]+)\]", data)]
    assert len(rows) == 21
    return data.removeprefix("private "), rows


def emit_mass(seed, label, cap):
    tail = NAMES[label] + str(seed)
    source = (PILOT / f"Frobenius{tail}.lean").read_text()
    mids, mid = array(source, "midpoint")
    widths, width = array(source, "width")
    scales = re.findall(r"^def (?:scale|widthScale) : ℤ := (\d+)$", source, re.M)
    assert len(scales) == 2 and scales[0] == scales[1]
    scale = int(scales[0])
    columns = len(mid[0])
    assert all(len(row) == columns for row in mid + width)
    assert sum((abs(x)+e)**2 for m,w in zip(mid,width,strict=True)
               for x,e in zip(m,w,strict=True))*cap.denominator**2 <= (scale*cap.numerator)**2
    name = "FrobeniusMass" + tail
    lean = f"""import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 60000

namespace MUB6Joint.PilotBox.{name}

/-- Common denominator for both exact entry arrays. -/
def scale : Int := {scale}

/-- Number of columns in the projected tensor. -/
def columns : Nat := {columns}

/-- Exact numerators of the projected coefficient centers. -/
{mids}

/-- Exact numerators of the projected entrywise radii. -/
{widths}

/-- Lookup with zero outside the represented rectangle. -/
def entry (data : Array (Array Int)) (i j : Nat) : Int :=
  ((data[i]?).getD #[])[j]?.getD 0

/-- Sum the squared bounds of the represented entries in row order. -/
def mass : Int :=
  (List.ofFn fun i : Fin 21 =>
    (List.ofFn fun j : Fin columns =>
      ((Int.ofNat (entry midpointData i j).natAbs) + entry widthData i j)^2).sum).sum

/-- The same frobenius bound with the rational denominators cleared. -/
theorem checked : mass * ({cap.denominator} : Int)^2 ≤ (scale*{cap.numerator})^2 := by
  decide +kernel

#print axioms checked

end MUB6Joint.PilotBox.{name}
"""
    path = PILOT / (name + ".lean")
    if path.exists():
        assert path.read_text() == lean
    else:
        path.write_text(lean)
    return name


def emit_operator(seed, label, cap, mass_module, *, prefix="FrobeniusMassOperator", unfold=()):
    name = prefix + NAMES[label] + str(seed)
    exposed = ", ".join(f"{mass_module}.{decl}" for decl in ("mass", *unfold))
    lean = f"""import MUB6Joint.PilotBox.{mass_module}
import MUB6Joint.PilotBox.CenteredBoxNorm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.{name}
open Matrix TangentArithmetic
open {mass_module} (columns entry midpointData widthData)

/-- The unchanged common scale of the projected interval. -/
abbrev scale : ℤ := {mass_module}.scale

/-- The radii use the same integer scale as the interval midpoints. -/
abbrev widthScale : ℤ := scale

/-- The original integer matrix of interval midpoints. -/
def midpoint : Matrix (Fin 21) (Fin columns) ℤ :=
  Matrix.of fun i j => entry midpointData i j

/-- The original integer matrix of entrywise outward radii. -/
def width : Matrix (Fin 21) (Fin columns) ℤ :=
  Matrix.of fun i j => entry widthData i j

private theorem mass_le :
    ((∑ i, ∑ j, (absInt (midpoint i j)+width i j)^2 : ℤ) : ℚ)/(scale : ℚ)^2 ≤
      ({cap.numerator}/{cap.denominator} : ℚ)^2 := by
  let total : ℤ := ∑ i, ∑ j, (absInt (midpoint i j)+width i j)^2
  have mass_eq : {mass_module}.mass = total := by
    simp only [{exposed}, total, List.sum_ofFn, midpoint, width, Matrix.of_apply, absInt]
  have checked : total * ({cap.denominator} : ℤ)^2 ≤ (scale*{cap.numerator})^2 := by
    simpa only [mass_eq] using {mass_module}.checked
  have checkedQ : (total : ℚ) * ({cap.denominator} : ℚ)^2 ≤ ((scale : ℚ)*{cap.numerator})^2 := by
    exact_mod_cast checked
  have positive : (0 : ℚ) < scale := by
    exact_mod_cast (show (0 : ℤ) < scale by decide +kernel)
  change (total : ℚ)/(scale : ℚ)^2 ≤ ({cap.numerator}/{cap.denominator} : ℚ)^2
  apply (div_le_iff₀ (sq_pos_of_pos positive)).mpr
  calc
    (total : ℚ) ≤ ((scale : ℚ)*{cap.numerator})^2 / ({cap.denominator} : ℚ)^2 :=
      (le_div_iff₀ (by norm_num)).mpr checkedQ
    _ = ({cap.numerator}/{cap.denominator} : ℚ)^2 * (scale : ℚ)^2 := by ring

/-- The cleared integer mass bound certifies the Euclidean operator norm throughout the interval. -/
theorem operator_bound (a : Matrix (Fin 21) (Fin columns) ℝ)
    (inside : ∀ i j, |a i j - (midpoint i j : ℝ)/(scale : ℝ)| ≤ (width i j : ℝ)/(widthScale : ℝ))
    (v : EuclideanSpace ℝ (Fin columns)) : ‖Matrix.toEuclideanLin a v‖ ≤
      ({cap.numerator}/{cap.denominator} : ℝ)*‖v‖ := by
  have bound := CenteredBoxNorm.norm_le a midpoint width scale (by decide +kernel)
    ({cap.numerator}/{cap.denominator} : ℚ) (by decide +kernel) inside mass_le v
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using bound

#print axioms operator_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``operator_bound do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

end MUB6Joint.PilotBox.{name}
"""
    path = PILOT / (name + ".lean")
    if path.exists():
        assert path.read_text() == lean
    else:
        path.write_text(lean)
    return name


if __name__ == "__main__":
    data = json.loads((t / "group00-combined-frobenius-box-probe.json").read_bytes())["2346"]["frobenius_bounds"]
    for label, cap in data.items():
        number = Fraction(cap)
        mass_module = emit_mass(2346, label, number)
        print(mass_module, emit_operator(2346, label, number, mass_module), cap, flush=True)
