"""Emit a kernel-checkable exact nonsingularity proof for the published 4-by-4 seed frames."""
import argparse
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
SOURCE = HERE / "sources/no-four-mubs/seed_atlas_certificate.json.gz"
DIGEST = "33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf"


def integer_frame(entries):
    scaled = []
    for value in entries:
        # Parse hexadecimal dyadics without a decimal or binary floating-point conversion.
        mantissa, power = value.lower().split("p")
        left, right = mantissa.split(".")
        number = int(left + right, 16)
        scaled.append(Fraction(number) * Fraction(2) ** (int(power) - 4 * len(right)))
    if len(scaled) != 16:
        raise ValueError("expected sixteen row-major entries")
    den = max(x.denominator for x in scaled)
    integers = [int(x * den) for x in scaled]
    assert all(Fraction(a, den) == x for a, x in zip(integers, scaled))
    rows = ["![" + ",".join(map(str, integers[i:i + 4])) + "]" for i in range(0, 16, 4)]
    return "  ⟨" + str(den) + ", ![" + ",".join(rows) + "]⟩"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int, default=2775)
    args = parser.parse_args()
    blob = SOURCE.read_bytes()
    if hashlib.sha256(blob).hexdigest() != DIGEST:
        raise ValueError("atlas digest mismatch")
    seeds = json.loads(gzip.decompress(blob))["seeds"]
    if len(seeds) != 2775 or not 0 <= args.start < args.stop <= len(seeds):
        raise ValueError("invalid seed range")
    fragments = []
    names = []
    for first in range(args.start, args.stop, 20):
        stop = min(first + 20, args.stop)
        name = f"rows{first}"
        names.append(name)
        rows = ",\n".join(integer_frame(seed["Mth"]) for seed in seeds[first:stop])
        fragments.append(f"def {name} : List Frame := [\n{rows}]\n"
                         f"private theorem {name}_ok : {name}.all Frame.check = true := by decide +kernel\n")
    chunks = ", ".join(names)
    base = (HERE / "formalization/AtlasFrameCheck.lean").read_text()
    proof = "\n".join([
        "namespace QatlibOpenQuestions.MUB6.AtlasFrames",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 32768",
        *fragments,
        f"def chunks : List (List Frame) := [{chunks}]",
        "theorem all_checked : chunks.flatten.all Frame.check = true := by",
        "  simp [chunks, " + ", ".join(name + "_ok" for name in names) + "]",
        "theorem actual_frame_isUnit_det (f : Frame) (hf : f ∈ chunks.flatten) :",
        "    IsUnit f.realMatrix.det := f.sound ((List.all_eq_true.mp all_checked) f hf)",
        f"theorem actual_frame_count : chunks.flatten.length = {args.stop - args.start} := by decide +kernel",
        "end QatlibOpenQuestions.MUB6.AtlasFrames\n"])
    args.output.write_text(base + "\n" + proof)
    print(f"exported {args.stop - args.start} exact frames from seed {args.start} through {args.stop - 1}")


if __name__ == "__main__":
    main()
