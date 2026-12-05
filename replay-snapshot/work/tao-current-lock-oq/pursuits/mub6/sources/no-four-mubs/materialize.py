"""Prepare both locked Lake entry points from the archived MUB6 Lean sources."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory

from split_sc175_sigma import split as split_sigma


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


SC175_DIGEST = "816d8355654affd73c5eebabad3f6bfa6465660f349d07383d5978d6e4464bfc"


def split_sc175(root: Path) -> None:
    """Give the 144 released hint checks independent module targets, preserving their declarations."""
    base = root / "kernel_atlas/lean/KernelAtlas/X/SC175"
    slabs = [(base / f"H2Slab{i:02d}.lean").read_bytes() for i in range(12)]
    digest = hashlib.sha256()
    for raw in slabs:
        digest.update(len(raw).to_bytes(8, "big"))
        digest.update(raw)
    if digest.hexdigest() != SC175_DIGEST:
        raise ValueError("SC175 slab sources differ from the pinned release")

    ending = b"end NoFourMUBs.KernelAtlas.X.SC175\n"
    cells = {}
    wrappers = {}
    for i, raw in enumerate(slabs):
        starts = list(re.finditer(rb"^noncomputable def hs_(\d+)_(\d+) : ", raw, re.M))
        if [(int(m[1]), int(m[2])) for m in starts] != [(i, j) for j in range(12)]:
            raise ValueError(f"unexpected hint definitions in slab {i}")
        header = raw[:starts[0].start()]
        stop = len(raw) - len(ending)
        offsets = [m.start() for m in starts] + [stop]
        imports = []
        blocks = []
        for j, (lo, hi) in enumerate(zip(offsets, offsets[1:])):
            block = raw[lo:hi]
            proof = (f"theorem sub2_{i}_{j} : subL cfg t2cfg (leafLH labs2 labT2 408) "
                     f"T1_{i} T2_{j} L3 L4 L5 hs_{i}_{j} = true := by decide +kernel\n").encode()
            if block.count(proof) != 1 or block.count(b"\ntheorem ") != 1:
                raise ValueError(f"unexpected proof for SC175 cell {i}, {j}")
            name = f"Cell{i:02d}_{j:02d}"
            cells[base / "Subslabs" / (name + ".lean")] = header + block + ending
            imports.append(f"import KernelAtlas.X.SC175.Subslabs.{name}\n")
            blocks.append(block)
        if header + b"".join(blocks) + ending != raw:
            raise ValueError(f"SC175 slab {i} could not be recovered byte for byte")
        wrappers[base / f"H2Slab{i:02d}.lean"] = "".join(imports).encode()

    for path, data in cells.items():
        if path.exists() and path.read_bytes() != data:
            raise ValueError(f"conflicting SC175 source: {path}")
    (base / "Subslabs").mkdir(exist_ok=True)
    for path, data in cells.items():
        if not path.exists():
            path.write_bytes(data)
    for path, data in wrappers.items():
        path.write_bytes(data)


def prepare(target: Path, native: bool = False, joint: bool = False, split: bool = False) -> None:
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
        if split:
            split_sc175(root)
            if not native:
                for source in ("PilotSlabs.lean", "PilotSlabBars.lean", "PilotPlacement.lean"):
                    shutil.copy2(HERE / "sc175" / source, root / "kernel_atlas/lean/KernelAtlas/X/SC175")
                shutil.copy2(HERE / "sc175/SlabDisplacement.lean", root / "lean/NoFourMUBs/X")
                split_sigma(root / "kernel_atlas/lean/KernelAtlas/X/SC175")
        if not native:
            direct = HERE / "sc175/direct-geometry"
            for module in sorted(direct.rglob("*.lean")):
                target_module = root / module.relative_to(direct)
                if target_module.exists():
                    raise FileExistsError(target_module)
                target_module.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(module, target_module)
        root.rename(target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path, help="new directory in an existing parent")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--joint", action="store_true", help="use shared support modules from the OQ checkout")
    modes.add_argument("--native", action="store_true", help="use the upstream compiler and dependency locks")
    parser.add_argument("--split-sc175", action="store_true", help="compile each original SC175 sub-slab separately")
    args = parser.parse_args()
    prepare(args.target.resolve(), native=args.native, joint=args.joint, split=args.split_sc175)
