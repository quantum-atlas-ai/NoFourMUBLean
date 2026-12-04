"""Compile the first C1 field with the release's definitions and the OQ physical proof."""
from argparse import ArgumentParser
import hashlib
from pathlib import Path
import re
import tarfile

from materialize import ARCHIVE, DIGEST


BASIC_SHA = "3103079b18ae8340e5b544a85a68c19bc0ea6558070bb8e82ce92f16a4e6a5d4"


def declarations(text, names):
    """Extract each named declaration up to the next blank line in the pinned source."""
    result = []
    for name in names.split():
        pattern = rf"^(?:noncomputable )?(?:def|abbrev|lemma) {name}(?=\s|\()"
        starts = list(re.finditer(pattern, text, re.MULTILINE))
        if len(starts) != 1:
            raise ValueError(f"expected one declaration of {name}")
        result.append(text[starts[0].start():].split("\n\n", 1)[0])
    return "\n".join(result)


def render(basic_path, bridge_path):
    basic = basic_path.read_bytes()
    if hashlib.sha256(basic).hexdigest() != BASIC_SHA:
        raise ValueError("unexpected Hadamard6.Basic at the release's pinned dependency")
    if hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("unexpected release archive")
    with tarfile.open(ARCHIVE) as archive:
        license_text = archive.extractfile("LICENSE").read().decode()

        def source(name):
            return archive.extractfile(f"lean/NoFourMUBs/{name}.lean").read().decode()
        step, seed, cert = (source(s) for s in ("Step2/Statements", "SeedAtlas/Seed", "SeedAtlas/Cert"))
        phase, transfer = source("Horizontal"), source("Transfer")
    # Several single-line declarations occur consecutively in each original module.
    # Take their complete source blocks in their original order.
    def block(text, start, stop):
        return text[text.index(start):text.index(stop, text.index(start))]
    basic = basic.decode()
    defs = [
        "noncomputable section\nopen Matrix\nnamespace Hadamard6",
        block(basic, "abbrev I3 :=", "/-- Every entry"),
        declarations(basic, "EntrywiseUnit IsHadamard corner"),
        "end Hadamard6\nopen Hadamard6\nnamespace NoFourMUBs",
        declarations(phase, "RMat6 phaseMat"), declarations(transfer, "sumsq"),
        "section\nattribute [local instance] Matrix.frobeniusNormedAddCommGroup",
        declarations(transfer, "frob frob_eq_sqrt"),
        "end\nnamespace Step2",
        block(step, "abbrev Seed :=", "/-- The positive matched relation"),
        "end Step2\nopen Step2\nnamespace SeedAtlas",
        declarations(seed, "wnorm seedOf psi osgn MatchedO"),
        declarations(cert, "tang wind RowColEquiv RepO"),
    ]
    hC1 = block(cert, "  hC1 : ", "  stageC :").removeprefix("  hC1 : ").strip()
    defs.extend([
        "def ProjectedC1 (theta0 : Fin 4 → ℝ) (Mth : Matrix (Fin 4) (Fin 4) ℝ) "
        "(r : ℝ) (o : ℤˣ) (P : RMat6) (U : Fin 4 → RMat6) (n : ℝ) : Prop :=\n  " + hC1,
        "end SeedAtlas\nend NoFourMUBs\nend",
    ])
    bridge = bridge_path.read_text()
    imports, proof = bridge.split("namespace MUB6Joint.FirstSeed", 1)
    if imports.count("import NoFourMUBs.SeedAtlas.Cert\n") != 1:
        raise ValueError("the joint consumer must import the original certificate module")
    imports = imports.replace("import NoFourMUBs.SeedAtlas.Cert\n", "import Mathlib.Analysis.Matrix.Normed\n")
    consume = """
namespace MUB6Joint.FirstSeed
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas Neighborhood.Seed0 FirstActualEnclosure
open QatlibOpenQuestions.MUB6.SeedSide (rationalPoint)

theorem released_field : ProjectedC1 (rationalPoint Center.Seed0.horizontalTheta)
    (NormalGram.lift originalFrame) originalRadius 1
    (convertMatrix (NormalGram.lift StoredJacobian.Seed0.stored))
    (fun a => convertMatrix (storedDirections a)) WholeBall.Seed0.calibrated.budget :=
  first_hC1

#print axioms released_field
run_cmd do
  for ax in ← Lean.collectAxioms ``released_field do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.FirstSeed
"""
    notice = "/- Source declarations from the pinned NoFourMUBs release.\n" + license_text + "\n-/\n"
    return "module\n\n" + imports + notice + "\n\n".join(defs) + "\nnamespace MUB6Joint.FirstSeed" + proof + consume


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("basic", type=Path, help="original pinned Hadamard6/Basic.lean")
    parser.add_argument("bridge", type=Path, help="MUB6Joint/FirstSeed.lean")
    parser.add_argument("output", type=Path, help="generated standalone Lean file")
    args = parser.parse_args()
    args.output.write_text(render(args.basic, args.bridge), encoding="utf-8")
