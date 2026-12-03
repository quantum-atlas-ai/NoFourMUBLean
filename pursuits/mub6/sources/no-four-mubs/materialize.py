"""Prepare both locked Lake entry points from the archived MUB6 Lean sources."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "nofour-827b4837.tar.gz"
DIGEST = "ebf6387fbc2698177843aeea53ef998a9e7da3f9abdf50ff20f3746f09832ba8"
COMMIT = "827b48379bf52fc0272654afe54f682f7eb77036"
HADAMARD = "57b03025ecbe259e474281f49e201ea7cb474e34"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def joint_lakefile(config: str) -> str:
    """Use the OQ checkout as the single provider of the shared basis and Tao modules."""
    prefix, section, standalone = config.partition('[[lean_lib]]\nname = "QatlibOpenQuestions"')
    if not section or '[[lean_lib]]' in standalone:
        raise ValueError("unexpected standalone support library layout")
    return prefix.rstrip() + "\n"


def prepare(target: Path, native: bool = False, joint: bool = False) -> None:
    if native and joint:
        raise ValueError("joint builds use the OQ Lean 4.35 toolchain")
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
        support = HERE / "replay-support"
        certificates = support / "Certificates"
        shutil.copy2(certificates / "TaoLabelRadius.lean", consumers / "TaoLabelRadius.lean")
        if not joint:
            graph_modules = root / "lean/QatlibOpenQuestions/OpenQuestions/MUB6"
            graph_modules.mkdir(parents=True)
            for name in (certificates, support / "MathlibBases"):
                for module in sorted(name.glob("*.lean")):
                    if module.name != "TaoLabelRadius.lean":
                        shutil.copy2(module, graph_modules / module.name)
        # Keep all library roots within the project as required by qatlib-env.
        if native:
            shutil.copy2(HERE / "native-lakefile.toml", root / "lakefile.toml")
            for name in ("lake-manifest.json", "lean-toolchain"):
                shutil.copy2(root / "lean" / name, root / name)
        else:
            subprocess.run(
                ["git", "apply", "--no-index", str(HERE / "port-435" / "proofs.patch")],
                cwd=root, check=True,
            )
            for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
                shutil.copy2(HERE / "port-435" / name, root / name)
            if joint:
                config = root / "lakefile.toml"
                config.write_text(joint_lakefile(config.read_text()))
        manifest = json.loads((root / "lake-manifest.json").read_text())
        pins = {p["name"]: p["rev"] for p in manifest["packages"]}
        mathlib = "51e6992efd06126df61a496bebf8f49482a4e129" if native else MATHLIB
        if pins["mathlib"] != mathlib or pins["hadamard6_formal"] != HADAMARD:
            raise ValueError("manifest does not match the research pins")
        root.rename(target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path, help="new directory in an existing parent")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--joint", action="store_true", help="use shared support modules from the OQ checkout")
    modes.add_argument("--native", action="store_true", help="use the upstream compiler and dependency locks")
    args = parser.parse_args()
    prepare(args.target.resolve(), native=args.native, joint=args.joint)
