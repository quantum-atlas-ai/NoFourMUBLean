"""Bind cycle radii and the operator norm to the published radian input."""
from fractions import Fraction
import json
from pathlib import Path
from time import sleep

from continue_proofs_dec03 import build

session = Path(__file__).resolve().parent
raw = session / "seed1-from-original-source-stagec"
native = session / "sc175-factored-release"
prefix = "KernelAtlas.Seed1Check"
owner = native / "kernel_atlas/lean/KernelAtlas/Seed1Check"
sources = json.loads((raw / "exact-inputs.json").read_text())
old_namespace = "NoFourMUBs.KernelAtlas.Seed1Check"
namespace = "NoFourMUBs.KernelAtlas.Seed1Physical96"

def rational(s):
    val = Fraction(s)
    return f"({val.numerator} : ℚ) / {val.denominator}"

radii = "\n".join(f"def {name} : ℚ := {rational(sources['radii_radians'][key])}"
                  for key, name in (("rH", "rPublished"), ("n", "nPublished"),
                                    ("rcol", "colPublished"), ("rF", "fullPublished")))
(owner / "PublishedRadii.lean").write_text(f"""import {prefix}.Precision96
import Lean.Util.CollectAxioms

/-! Exact comparison of all four published seed 1 radii with the checker bounds. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace {namespace}
open NoFourMUBs.KernelAtlas

{radii}

private theorem castPiLo : (piLo : ℝ) ≤ Real.pi := by
  have := Real.pi_gt_d20
  unfold piLo
  push_cast
  norm_num at this ⊢
  linarith

private theorem cycleRadius_le (a B : ℚ) (nonneg : 0 ≤ B) (h : a ≤ B * (2 * piLo)) :
    (a : ℝ) / (2 * Real.pi) ≤ (B : ℝ) := by
  have lo : (a : ℝ) ≤ (B : ℝ) * (2 * (piLo : ℝ)) := by exact_mod_cast h
  apply (div_le_iff₀ (show (0 : ℝ) < 2 * Real.pi by positivity)).mpr
  exact lo.trans (mul_le_mul_of_nonneg_left (by linarith [castPiLo]) (Rat.cast_nonneg.mpr nonneg))

/-- The full-frame and column radii and both chart radii lie within their checked bounds. -/
theorem bounds :
    (rPublished : ℝ) / (2 * Real.pi) ≤ (tq2.rHbar : ℝ) ∧
    (nPublished : ℝ) / (2 * Real.pi) ≤ (tq2.nbar : ℝ) ∧
    (colPublished : ℝ) / (2 * Real.pi) ≤ (pq.rbar : ℝ) ∧
    (fullPublished : ℝ) / (2 * Real.pi) ≤ (pq.rFbar : ℝ) := by
  refine ⟨cycleRadius_le _ _ ?_ ?_, cycleRadius_le _ _ ?_ ?_,
    cycleRadius_le _ _ ?_ ?_, cycleRadius_le _ _ ?_ ?_⟩ <;> decide +kernel

#print axioms bounds
run_cmd do
  for ax in ← Lean.collectAxioms ``bounds do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

end {namespace}
""")

def main():
    prepare = "seed1-96bit-original-tangent-rational-parameters"
    end = session / (prepare + ".exit")
    log = session / (prepare + ".log")
    while not (end.exists() and log.exists() and end.stat().st_mtime_ns >= log.stat().st_mtime_ns):
        sleep(30)
    if end.read_text().strip() != "0":
        raise RuntimeError("rational tangent parameters require repair")
    build("seed1-96bit-bind-the-four-published-radii", native, [f"{prefix}.PublishedRadii"])

if __name__ == "__main__":
    main()
