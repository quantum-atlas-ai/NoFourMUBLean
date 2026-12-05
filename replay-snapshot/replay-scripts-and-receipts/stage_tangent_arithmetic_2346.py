"""Bind the exact seed 2346 tables to separate Lean kernel arithmetic checks."""

from fractions import Fraction
from pathlib import Path
import json
import math

import check_fourier_group00_tangent as tangent

root = Path(__file__).resolve().parent / "group00-geometry-qa"
program = tangent.RECEIPT
record = json.loads(program.read_bytes())["seeds"]["2346"]
B = record["left_inverse_numerators"]
h = tangent.read_centers(tangent.JOINT / "PilotBox/Seed2346.lean")
cols = tangent.read_normal_columns(
    tangent.MUB6 / "SeedAtlasFrozenFrameData.lean", tangent.MUB6 / "SeedAtlasFrozenBasisData.lean"
)
mids, radii = zip(*(tangent.gram_derivative(col, h) for col in cols))
caps = []
for i, row in enumerate(B):
    weights = [Fraction(value, tangent.PROPOSAL_SCALE) for value in row]
    values = []
    for j, (mid, rad) in enumerate(zip(mids, radii)):
        center = sum(w * x for w, x in zip(weights, mid))
        width = sum(abs(w) * x for w, x in zip(weights, rad))
        values.append((abs(int(i == j) - center) + width) ** 2)
    caps.append(math.ceil(sum(values) * 2**40))
assert sum(caps) * 2048**2 <= 2**40

lean_b = ",\n    ".join("![" + ", ".join(map(str, row)) + "]" for row in B)
lean_caps = ", ".join(map(str, caps))
dest = root / "MUB6Joint/PilotBox/TangentArithmetic2346.lean"
dest.write_text(f"""import MUB6Joint.PilotBox.TangentMatrixBounds
import MUB6Joint.PilotBox.Seed2346
import MUB6Joint.PilotBox.Group00FrameData
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.TangentArithmetic.Seed2346
open QatlibOpenQuestions.MUB6.FourierSeedReuse

private def u := Group00.seed2346.frame
private def m := MUB6Joint.PilotBox.Group00FrameData.frame2346
private def h := MUB6Joint.PilotBox.Seed2346.tables

/-- The released product-box coordinates equal the integer coefficients in the arithmetic checks. -/
theorem scaled_weights : TangentIntervals.BoundWeights h := by
  decide +kernel

/-- Dyadic numerator of the left approximate inverse for the published center. -/
def inverse : Inverse := Matrix.of ![
    {lean_b}]

/-- Squared Frobenius bounds for individual rows, scaled by 2 to the power 40. -/
def caps : Fin 21 → ℤ := ![{lean_caps}]

/-- The exact four coordinate readings admit the chosen integer scale. -/
theorem chart_scale : ∀ a k, (chartScaled m a k).den = 1 := by decide +kernel

/-- The common scale of the integer frame is positive. -/
theorem scale_pos : 0 < correctedScale u := by decide +kernel

/-- All row and column sums of the corrected integer columns vanish. -/
theorem centered : (∀ i k, (∑ j : Fin 6, corrected u m i j k) = 0) ∧
    (∀ j k, (∑ i : Fin 6, corrected u m i j k) = 0) := by
  constructor <;> decide +kernel

/-- The released parameter readings of each corrected frame column are preserved exactly. -/
theorem readings : ∀ a k,
    (reading (corrected u m) (corners a).1 (corners a).2 k : ℚ) =
      (correctedScale u : ℚ) * m a k := by
  decide +kernel

/-- The checked integer tangent is realized by the original chart's normal coordinates. -/
theorem chart_tangent :
    ∃ a : QatlibOpenQuestions.MUB6.SeedAtlas.SourceChartCoordinates.TangentNormal,
      ∀ j, QatlibOpenQuestions.MUB6.SeedAtlas.SourceChartCoordinates.tangentColumn
        (fun i k => (m i k : ℝ)) a j =
          TangentCoordinates.ofScaled (corrected u m) (correctedScale u) j := by
  apply TangentCoordinates.realize
  · exact TangentCoordinates.scaled_horizontal _ _ centered.1 centered.2
  · exact TangentCoordinates.scaled_reads _ _ scale_pos.ne' _ readings

/-- The centered correction changes the released frame by at most 2 to the power -30. -/
theorem adjustment :
    (∑ k : Fin 4, correctionColumn u m k) * (2^30 : ℤ)^2 ≤ (correctedScale u)^2 := by
  decide +kernel

/-- The full Gram derivative residual is bounded throughout the physical center box. -/
theorem residual :
    (∑ k : Fin 4, residualColumn h u m k) * (2^20 : ℤ)^2 ≤
      (productScale * correctedScale u)^2 := by
  decide +kernel

/-- The proposed left inverse has squared Frobenius norm at most 256. -/
theorem inverse_norm :
    (∑ i : Fin 21, inverseRow inverse i) ≤ 16^2 * inverseScale^2 := by
  decide +kernel

/-- Each row fits its exact integer bound throughout the physical center box. -/
theorem defect_rows : ∀ i : Fin 21,
    defectRow h inverse i * 2^40 ≤ caps i * defectScale^2 := by
  decide +kernel

/-- The row bounds sum to a squared Frobenius defect of at most 1 over 2048 squared. -/
theorem defect_total : (∑ i : Fin 21, caps i) * (2048 : ℤ)^2 ≤ 2^40 := by
  decide +kernel


/-- The certified defect is small as a linear operator on the original normal coordinates. -/
theorem physical_defect (actual : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box h (1/2^26) i k).Mem (actual i k))
    (x : EuclideanSpace ℝ (Fin 21)) :
    ‖x - Matrix.toEuclideanLin (TangentDefect.leftMatrix inverse)
      (Matrix.toEuclideanLin (TangentDefect.physicalNormal actual) x)‖ ≤ ‖x‖ / 2048 :=
  TangentMatrixBounds.defect_bound h actual inside scaled_weights inverse
    (TangentMatrixBounds.aggregate_rows h inverse caps defect_rows defect_total) x

run_cmd do
  for nm in [``scaled_weights, ``chart_scale, ``scale_pos, ``centered, ``readings, ``chart_tangent,
      ``adjustment, ``residual, ``inverse_norm, ``defect_rows,
      ``defect_total, ``physical_defect] do
    for ax in ← Lean.collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"

end MUB6Joint.PilotBox.TangentArithmetic.Seed2346
""")
print(dest)
