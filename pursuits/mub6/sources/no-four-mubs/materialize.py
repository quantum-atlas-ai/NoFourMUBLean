"""Prepare both locked Lake entry points from the archived MUB6 Lean sources."""

import argparse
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


def prepare(target: Path) -> None:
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

        shutil.copytree(HERE / "OQ", root / "lean/NoFourMUBs/OQ")
        # The root is the isolated 4.35 port.  lean/ retains the upstream Lake files.
        for filename in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            shutil.copy2(HERE / "port-435" / filename, root / filename)
        manifest = json.loads((root / "lake-manifest.json").read_text())
        pins = {p["name"]: p["rev"] for p in manifest["packages"]}
        if pins["mathlib"] != MATHLIB or pins["hadamard6_formal"] != HADAMARD:
            raise ValueError("port manifest does not match the research pins")
        root.rename(target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path, help="new directory in an existing parent")
    prepare(parser.parse_args().target.resolve())
