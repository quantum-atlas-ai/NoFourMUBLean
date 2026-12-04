"""Build a local source tree linking the certified SC175 windows to the original continuous geometry."""

import argparse
from bisect import bisect_left
import hashlib
import json
from pathlib import Path
import shutil
import sys
import tarfile
from tempfile import TemporaryDirectory

from materialize import COMMIT, prepare

HERE = Path(__file__).resolve().parent
PURSUIT = HERE.parents[1]
sys.path.insert(0, str(PURSUIT / "experiments"))
from export_sc175_color_cover import decode_graph, row_declarations, write_graph
from project_sc175_arithmetic import GENERIC, declarations

# Geometry imports in the compiled consumer. The arithmetic package owns the other KernelAtlas modules.
GEOMETRY = [
    "Bins", "Labels", "Tables", "Tangent", "Tangent2", "Tangent2K", "Tangent2L",
    "Tangent2S", "Trig", "X.SC175.Data", "X.SC175.L2Data", "X.SC175.T2Data",
]
DATA = ("X/SC175/Data", "X/SC175/T2Data", "X/SC175/L2Data")
PREFIXES = [
    "KernelAtlas.SC175Replay", "KernelAtlas.X.SC175.HintParts", "KernelAtlas.X.SC175.HintData",
    "KernelAtlas.X.SC175.PhysicalParts", "KernelAtlas.X.SC175.Subslabs",
]
NAMED = ["KernelAtlas.Pack", "KernelAtlas.X.SC175.PackedSteps", "KernelAtlas.X.SC175.ReplaySteps"]


def share_declarations(geometry: Path, numbers: Path) -> None:
    moved = 0
    for module in [*GENERIC, *DATA]:
        path = geometry / "kernel_atlas/lean/KernelAtlas" / (module + ".lean")
        target = "Data" if module in DATA else "Numerics"
        imported = declarations((numbers / "KernelAtlas/SC175Replay" / (target + ".lean")).read_text())
        original = path.read_text()
        source = declarations(original)
        names = GENERIC[module].split() if module in GENERIC else source.keys() & imported.keys()
        lines = original.splitlines(keepends=True)
        offsets = [0]
        for line in lines:
            offsets.append(offsets[-1] + len(line))
        replaced = {}
        for name in names:
            body = source[name]
            if body != imported[name] or original.count(body) != 1:
                raise ValueError(f"conflicting definition of {module}.{name}")
            pos = original.index(body)
            first = bisect_left(offsets, pos)
            stop = bisect_left(offsets, pos + len(body))
            if offsets[first] != pos:
                raise ValueError(f"invalid declaration boundary for {name}")
            if first and lines[first - 1].rstrip().endswith("-/"):
                begin = first - 1
                while begin and not lines[begin].startswith("/--"):
                    begin -= 1
                if lines[begin].startswith("/--"):
                    first = begin
            while first and lines[first - 1].startswith("set_option ") and lines[first - 1].rstrip().endswith(" in"):
                first -= 1
            for i in range(first, stop):
                if i in replaced:
                    raise ValueError(f"overlapping source declarations in {module}")
                replaced[i] = "\n" if i == first else ""
        path.write_text(f"import KernelAtlas.SC175Replay.{target}\n" +
                        "".join(replaced.get(i, line) for i, line in enumerate(lines)))
        moved += len(names)
    if moved != 975:
        raise ValueError(f"unexpected arithmetic declaration count {moved}")


def materialize(destination: Path) -> None:
    if destination.exists():
        raise FileExistsError(destination)
    meta = json.loads((PURSUIT / "notes/sc175-windows33.json").read_bytes())
    archive = PURSUIT.parents[1] / meta["archive"]
    if meta["upstream"] != COMMIT or hashlib.sha256(archive.read_bytes()).hexdigest() != meta["archive_sha256"]:
        raise ValueError("the window archive does not match its verified input")
    with TemporaryDirectory(dir=destination.parent) as working:
        root = Path(working) / "project"
        geometry = root / "geometry"
        numbers = root / "sc175-light-qa"
        numbers.mkdir(parents=True)
        with tarfile.open(archive) as bundle:
            bundle.extractall(numbers, filter="data")
        shutil.copyfile(HERE / "sc175/LabelSizes.lean", numbers / "KernelAtlas/SC175Replay/LabelSizes.lean")
        prepare(geometry, joint=True)
        share_declarations(geometry, numbers)
        for source in (HERE / "sc175/window-geometry").rglob("*.lean"):
            target = geometry / source.relative_to(HERE / "sc175/window-geometry")
            target.parent.mkdir(parents=True, exist_ok=True)
            if target.exists():
                raise FileExistsError(target)
            shutil.copyfile(source, target)

        kernels = geometry / "kernel_atlas/lean"
        sc175 = kernels / "KernelAtlas/X/SC175"
        original_rows = (sc175 / "Rows2.lean").read_bytes()
        write_graph(kernels, decode_graph(original_rows))
        (sc175 / "RowValues.lean").write_bytes(row_declarations(original_rows))
        color = sc175 / "ColorCertificate"
        lookup = color / "SourceRows.lean"
        lookup_import = "import KernelAtlas.X.SC175.Rows2\n"
        lookup_source = lookup.read_text()
        if lookup_source.count(lookup_import) != 1:
            raise ValueError("unexpected source row table import")
        lookup.write_text(lookup_source.replace(lookup_import, "import KernelAtlas.X.SC175.RowValues\n"))
        shutil.copyfile(HERE / "sc175/ReleasedGraph.lean", color / "Released.lean")
        names = ["KernelAtlas." + key for key in GEOMETRY]
        names.append("KernelAtlas.X.SC175.RowValues")
        names.extend("KernelAtlas.X.SC175.ColorCertificate." + path.stem for path in sorted(color.glob("*.lean")))
        config = geometry / "lakefile.toml"
        contents = config.read_text().replace('defaultTargets = ["NoFourMUBs.OQ.Global"]',
                                              'defaultTargets = ["SC175Consumer", "SC175Consumer.Windows33"]')
        old = 'name = "KernelAtlas"\nsrcDir = "kernel_atlas/lean"'
        if contents.count(old) != 1:
            raise ValueError("unexpected original kernel library layout")
        contents = contents.replace(old, 'name = "KernelAtlasGeometry"\nsrcDir = "kernel_atlas/lean"\n'
                                    f'roots = {json.dumps(names)}\nglobs = {json.dumps(names)}')
        config.write_text(contents + '\n[[require]]\nname = "Mub6LightReplay"\npath = "../sc175-light-qa"\n'
                          '\n[[lean_lib]]\nname = "SC175Consumer"\n')
        owned = (numbers / "lakefile.toml").read_text()
        (numbers / "sc175-owned.toml").write_text(owned + "\nroots = " + json.dumps(PREFIXES + NAMED) +
            "\nglobs = " + json.dumps([key + ".*" for key in PREFIXES] + NAMED) + "\n")
        manifest = geometry / "lake-manifest.json"
        lock = json.loads(manifest.read_bytes())
        lock["packages"].append({"type": "path", "name": "Mub6LightReplay", "scope": "",
                                 "dir": "../sc175-light-qa", "inherited": False,
                                 "configFile": "sc175-owned.toml", "manifestFile": "lake-manifest.json"})
        manifest.write_text(json.dumps(lock, indent=2) + "\n")
        root.rename(destination)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    materialize(parser.parse_args().destination.resolve())
