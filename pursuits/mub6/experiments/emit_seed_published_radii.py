"""Generate the exact four radian-to-cycle radius obligations for any released seed.

The original atlas and tangent norm inventory are hash-pinned. The resulting
Lean source must be checked with the corresponding physical input object.
"""
import argparse
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path

from check_atlas_tangent_norms import EXPECTED_SHA256, UPSTREAM, read_atlas, scaled_integers, gram_gap_positive

NOTES = Path(__file__).resolve().parents[1] / "notes"
NORMS_SHA256 = "dcd9eb789eacbda82b61395bc54d13b49ec55b38779e8354ad27740a632e50df"


def values(index):
    seeds = read_atlas()
    if not 0 <= index < len(seeds) or len(seeds) != 2775:
        raise ValueError("invalid original seed index")
    raw = (NOTES/"atlas-tangent-norm-bounds.json.gz").read_bytes()
    if hashlib.sha256(raw).hexdigest() != NORMS_SHA256:
        raise ValueError("unexpected tangent norm inventory")
    norms = json.loads(gzip.decompress(raw))
    if (norms["upstream"], norms["atlas_sha256"], len(norms["bounds"])) != (
            UPSTREAM, EXPECTED_SHA256, len(seeds)):
        raise ValueError("atlas and tangent norm inventory differ")
    seed = seeds[index]
    bounds = norms["bounds"][index]
    _, rows, tcol, tnorm = scaled_integers(seed, bounds)
    if not (gram_gap_positive(rows, tnorm) and all(gram_gap_positive(rows[i::6], tcol) for i in range(6))):
        raise ValueError("published norm bounds failed")
    r, n, col, full = [Fraction.from_float(float.fromhex(s)) for s in (seed["r"], seed["n"], *bounds)]
    return {"rPublished":r, "nPublished":n, "colPublished":col*r+n, "fullPublished":full*r+n}


def source(index):
    vals = values(index)
    base = f"NoFourMUBs.KernelAtlas.Seed{index}Check.PhysicalPairs"
    ns = f"NoFourMUBs.KernelAtlas.Seed{index}Geometry"
    definitions = "\n".join(f"def {k} : ℚ := ({v.numerator} : ℚ) / {v.denominator}" for k,v in vals.items())
    q = chr(96)*2
    return f"""import KernelAtlas.Seed{index}Check.PhysicalPairs.Input
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

/-! Exact comparison of all four published seed {index} radii with the checker bounds. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace {ns}
open NoFourMUBs.KernelAtlas

{definitions}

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
    (rPublished : ℝ) / (2 * Real.pi) ≤ ({base}.tq2.rHbar : ℝ) ∧
    (nPublished : ℝ) / (2 * Real.pi) ≤ ({base}.tq2.nbar : ℝ) ∧
    (colPublished : ℝ) / (2 * Real.pi) ≤ ({base}.pq.rbar : ℝ) ∧
    (fullPublished : ℝ) / (2 * Real.pi) ≤ ({base}.pq.rFbar : ℝ) := by
  refine ⟨cycleRadius_le _ _ ?_ ?_, cycleRadius_le _ _ ?_ ?_,
    cycleRadius_le _ _ ?_ ?_, cycleRadius_le _ _ ?_ ?_⟩ <;> decide +kernel

#print axioms bounds
run_cmd do
  for ax in ← Lean.collectAxioms {q}bounds do
    unless #[{q}propext, {q}Classical.choice, {q}Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

end {ns}
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seed", type=int, required=True)
    args = parser.parse_args()
    value = source(args.seed)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(value)
