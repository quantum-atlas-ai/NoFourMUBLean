"""Prepare both locked Lake entry points from the archived MUB6 Lean sources."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import tarfile
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "nofour-827b4837.tar.gz"
DIGEST = "ebf6387fbc2698177843aeea53ef998a9e7da3f9abdf50ff20f3746f09832ba8"
COMMIT = "827b48379bf52fc0272654afe54f682f7eb77036"
HADAMARD = "57b03025ecbe259e474281f49e201ea7cb474e34"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def write_published_three(output: Path) -> None:
    """Replay the exact matrix lemmas of the locked Public Qatlib on native Mathlib."""
    source = gzip.decompress((HERE / "qatlib-product-bases.lean.gz").read_bytes())
    if hashlib.sha256(source).hexdigest() != "725a5ef0204b10ced683d1550f0af9c7eb25f0ee45c28461a99d4501f04ad0d7":
        raise ValueError("the Public Qatlib three-basis source differs from its lock")
    text = source.decode()
    first = text.index("noncomputable def omega :")
    last = text.index("noncomputable def bases :")
    preamble = text[:text.index("module")]
    preamble += """import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Published Qatlib matrix witnesses, replayed on the NoFourMUBS native lock. -/
set_option autoImplicit false
namespace NoFourMUBs.OQ.PublishedThree
open scoped Matrix
abbrev MatrixSix := Matrix (Fin 6) (Fin 6) ℂ

"""
    output.write_text(preamble + text[first:last] + "end NoFourMUBs.OQ.PublishedThree\n")


def prepare(target: Path, native: bool = False) -> None:
    if target.exists():
        raise FileExistsError(f"choose a new directory: {target}")
    if hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("source archive differs from the recorded SHA-256")
    with TemporaryDirectory(prefix="mub6-", dir=target.parent) as scratch:
        root = Path(scratch) / "replay"
        root.mkdir()
        with tarfile.open(ARCHIVE, "r:gz") as source:
            if source.pax_headers.get("comment") != COMMIT:
                raise ValueError("source archive records a different Git commit")
            source.extractall(root, filter="data")

        consumers = root / "lean/NoFourMUBs/OQ"
        shutil.copytree(HERE / "OQ", consumers)
        write_published_three(consumers / "PublishedThree.lean")
        graph_dir = HERE.parents[3] / "QatlibOpenQuestions/OpenQuestions/MUB6"
        shutil.copy2(graph_dir / "TaoLabelRadius.lean", consumers / "TaoLabelRadius.lean")
        graph_modules = root / "lean/QatlibOpenQuestions/OpenQuestions/MUB6"
        graph_modules.mkdir(parents=True)
        for name in ("TaoOrthogonalityGraph", "TaoOrthogonalityGraphData", "FourierAtlasRadius", "BasisModel",
                     "BasisMatrixData", "BasisMatrixBridge", "UnitaryBasisData", "UnitaryBasisBridge"):
            shutil.copy2(graph_dir / f"{name}.lean", graph_modules)
        # Keep all library roots within the project as required by qatlib-env.
        if native:
            shutil.copy2(HERE / "native-lakefile.toml", root / "lakefile.toml")
            for name in ("lake-manifest.json", "lean-toolchain"):
                shutil.copy2(root / "lean" / name, root / name)
        else:
            for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
                shutil.copy2(HERE / "port-435" / name, root / name)
        manifest = json.loads((root / "lake-manifest.json").read_text())
        pins = {p["name"]: p["rev"] for p in manifest["packages"]}
        mathlib = "51e6992efd06126df61a496bebf8f49482a4e129" if native else MATHLIB
        if pins["mathlib"] != mathlib or pins["hadamard6_formal"] != HADAMARD:
            raise ValueError("manifest does not match the research pins")
        root.rename(target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path, help="new directory in an existing parent")
    parser.add_argument("--native", action="store_true", help="use the upstream compiler and dependency locks")
    args = parser.parse_args()
    prepare(args.target.resolve(), native=args.native)
