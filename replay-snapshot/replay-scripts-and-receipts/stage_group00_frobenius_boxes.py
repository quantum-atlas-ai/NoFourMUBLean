"""Emit Frobenius checks for the four physical projected interval matrices."""

from fractions import Fraction
import json
import re

from continue_proofs_dec03 import t
from stage_remaining_group00_spectral_boxes import PILOT, NAMES


def part(text, start, end):
    return start + text.split(start, 1)[1].split(end, 1)[0].rstrip() + "\n"


def format_cap(cap):
    return f"{cap.numerator} / {cap.denominator}"


def new_module(seed, label, cap):
    suffix = NAMES[label]
    previous = f"Projected{suffix}{seed}"
    name = f"Frobenius{suffix}{seed}"
    original = (PILOT / (previous + ".lean")).read_text()

    scale_region = part(original, "/-- Common scale", "/-- Common diagonal target")
    data_region = part(original, "private def midpointData", "/-- Every entry of the integer Gram defect")
    data_region = re.sub(
        r"private def complementData .*?(?=private def widthData)", "", data_region, flags=re.S,
    )
    scales = re.findall(r"^def (?:scale|widthScale) : ℤ := (\d+)$", scale_region, re.M)
    assert len(scales) == 2 and scales[0] == scales[1]
    scale = int(scales[0])
    arrays = [part(data_region, f"private def {key}Data", "/-- Rows") for key in ("midpoint", "width")]
    mid, rad = [
        [[int(value) for value in row.split(", ")] for row in re.findall(r"#\[(-?\d[^\n\]]+)\]", text)]
        for text in arrays
    ]
    cols = len(mid[0])
    assert len(mid) == len(rad) == 21 and all(len(row) == cols for row in [*mid, *rad])
    assert all(e >= 0 for row in rad for e in row)
    mass = [sum((abs(m)+w)**2 for m,w in zip(row, radius, strict=True))
            for row, radius in zip(mid, rad, strict=True)]
    assert Fraction(sum(mass), scale**2) <= cap**2
    proof = f"""import MUB6Joint.PilotBox.CenteredBoxNorm
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace MUB6Joint.PilotBox.{name}
open Matrix TangentArithmetic

{scale_region}
{data_region}
/-- Outward squared Euclidean norms of the rows of the entrywise enclosure. -/
private def rowCaps : Fin 21 → ℤ := ![{', '.join(map(str, mass))}]

private def rowNormSq (i : Fin 21) : ℤ :=
  ∑ j, (absInt (midpoint i j) + width i j)^2

private theorem rows_checked (i : Fin 21) : rowNormSq i ≤ rowCaps i := by
  fin_cases i <;> decide +kernel

private theorem mass_le :
    ((∑ i, ∑ j, (absInt (midpoint i j)+width i j)^2 : ℤ) : ℚ)/(scale : ℚ)^2 ≤
      ({format_cap(cap)} : ℚ)^2 := by
  have intBound : (∑ i, rowNormSq i) ≤ ∑ i, rowCaps i :=
    Finset.sum_le_sum fun i _ => rows_checked i
  have ratBound : ((∑ i, rowNormSq i : ℤ) : ℚ) ≤ ((∑ i, rowCaps i : ℤ) : ℚ) := by
    exact_mod_cast intBound
  exact (div_le_div_of_nonneg_right ratBound (sq_nonneg _)).trans (by decide +kernel)

/-- Every matrix inside the original projected interval has the certified operator bound. -/
theorem operator_bound (a : Matrix (Fin 21) (Fin {cols}) ℝ)
    (inside : ∀ i j, |a i j - (midpoint i j : ℝ)/(scale : ℝ)| ≤ (width i j : ℝ)/(widthScale : ℝ))
    (v : EuclideanSpace ℝ (Fin {cols})) : ‖Matrix.toEuclideanLin a v‖ ≤
      ({format_cap(cap)} : ℝ)*‖v‖ := by
  have h := CenteredBoxNorm.norm_le a midpoint width scale (by decide +kernel)
    ({format_cap(cap)} : ℚ) (by decide +kernel) inside mass_le v
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using h

#print axioms operator_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``operator_bound do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

end MUB6Joint.PilotBox.{name}
"""
    target = PILOT / (name + ".lean")
    if target.is_file():
        assert target.read_text() == proof
    else:
        target.write_text(proof)
    return name


def emit():
    witness = json.loads((t / "group00-combined-frobenius-box-probe.json").read_bytes())
    for key, data in witness.items():
        assert Fraction(data["all"]["positive_self_mapping_slack"]) > 0
        for label, value in data["frobenius_bounds"].items():
            print(new_module(int(key), label, Fraction(value)), value, flush=True)


if __name__ == "__main__":
    emit()
