"""Rebuild the physical Gram certificates at the four Fourier pilot centers."""

import argparse
from pathlib import Path

from check_seed_atlas_cap_rows import ATLAS
from cover_seed_atlas_spheres import load_cert
from export_atlas_center_trig import pair
from export_atlas_frozen_basis import vector
from export_wholeball_stored_jacobian import data


def export(output: Path):
    """Generate the trig traces, matrix entries and rank checks on the genuine stored phases."""
    output.mkdir(exist_ok=True, parents=True)
    atlas = load_cert(ATLAS)
    for n in (2346, 2569, 2598, 2634):
        _, _, angles, zs, tr, raw, left = data(
            atlas["seeds"][n], jacobian_scale=16, left_denominator=16384
        )
        tag = f"Stored{n}"
        fqn = "MUB6Joint.PilotGram." + tag
        text = [
            "import MUB6Joint.PilotGram.Physical",
            "import Lean.Util.CollectAxioms",
            "",
            "set_option autoImplicit false",
            "set_option warningAsError true",
            "set_option maxHeartbeats 0",
            "set_option maxRecDepth 100000",
            "namespace " + fqn,
            "open Matrix QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse",
            "open NormalGram StoredJacobian",
            "",
        ]

        def table(name, typ, a):
            text.append(
                f"private def {name} : {typ} := Matrix.of ![\n  "
                + ",\n  ".join(map(vector, a))
                + "]\n"
            )

        for i, z in enumerate(zs):
            text.append(
                f"private def t{i} : Short := ⟨({z.numerator}/{z.denominator}), "
                + ", ".join(map(pair, tr[z]))
                + "⟩"
            )
        table(
            "data",
            "Matrix P (Fin 6) Short",
            [[f"t{zs.index(z)}" for z in row] for row in angles],
        )
        table("raw", "Matrix K N ℤ", raw)
        table("inverseInt", "Matrix N K ℤ", left)
        text += [
            "private def reference (i : K) (j : N) : ℚ := (raw i j : ℚ)/(6*65536)",
            "private def left (i : N) (j : K) : ℚ := (inverseInt i j : ℚ)/16384",
            "",
            f"private theorem angles_ok : ∀ p k, (data p k).angle = angle Group00.seed{n}.phases p k := by decide +kernel",
            "private theorem trace_ok : ∀ p k, (data p k).check = true := by decide +kernel",
            "private theorem entries_ok : ∀ i j, reference i j = linearGram (fun i k => (data (rowIndex i) k).coeff (isImag i)) i j := by decide +kernel",
            "private theorem rank_ok : good left (fun i j => 16*reference i j) := by decide +kernel",
            "",
            "/-- The actual phase derivative on this published pilot has a nonsingular positive Gram throughout the stated box. -/",
            f"theorem physical_gram (q : Matrix (Fin 6) (Fin 6) ℝ) (close : ∀ a b, |q a b - (Group00.seed{n}.phases a b:ℝ)| ≤ 1/131072) :",
            "    let A := frozenJac q",
            "    (Aᵀ*A).PosDef ∧ (Aᵀ*A).det ≠ 0 ∧ ((Aᵀ*A)⁻¹*Aᵀ)*A=1 :=",
            "  Physical.frozen_gram _ data reference left trace_ok angles_ok entries_ok rank_ok q close",
            "",
            "#print axioms physical_gram",
            "run_cmd do",
            "  for ax in ← Lean.collectAxioms ``physical_gram do",
            '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"',
            "end " + fqn,
            "",
        ]
        (output / (tag + ".lean")).write_text("\n".join(text))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    export(cli.parse_args().output)
