"""Project the pinned arithmetic declarations of the original SC175 checker into a Lean core project."""

import hashlib
import json
from pathlib import Path
import re
import subprocess


RELEASE = "827b48379bf52fc0272654afe54f682f7eb77036"
SOURCE = "kernel_atlas/lean/KernelAtlas"
GENERIC = {
    "Bins": ("V12 V12.zero V12.add V12.re V12.im CT CT.k CT.v CT.l CT.r Thr Cfg "
             "sqd nsq colRej newt dterm frobB rejN rejectB LeafFn"),
    "Tables": "idx",
    "Tangent": "mx mn TThr TCfg TCfg.Tp rowv",
    "Labels": "Lab wrapE labA labB labQ labS1 labS2 labTest labOK leafL",
    "Tangent2K": ("ZP zadd zsub zmul zabs znorm zsc sum6N sum6Z max6N all6 sum5N sum4N blenF newtF isqU "
                  "T2Lv T2Sc T2Cfg Rows sZ wZ JtZ RtZ BtZ NN hfield yZ ymag SqN lin2B scal2B colOf tang2B "
                  "BinFnH hd tl h5H h4H h3H h2H kidsH stepH allH"),
    "Tangent2L": "LeafFnH leafLH baseL binL top5L top4L top3L subL",
}
DECL = re.compile(r"^(?:noncomputable )?(?:def|abbrev|structure|inductive) ([a-zA-Z_][\w.']*)")


def source_text(upstream, module):
    return subprocess.check_output(
        ["git", "-C", str(upstream), "show", f"{RELEASE}:{SOURCE}/{module}.lean"], text=True)


def declarations(source):
    """Retain the complete original text of each data declaration, including its pattern branches."""
    lines = source.splitlines(keepends=True)
    records = {}
    for start, line in enumerate(lines):
        match = DECL.match(line)
        if match is None:
            continue
        stop = start + 1
        while stop < len(lines) and (not lines[stop].strip() or lines[stop][0].isspace()
                                     or re.fullmatch(r"\]+", lines[stop].rstrip())):
            stop += 1
        records[match[1]] = "".join(lines[start:stop]).rstrip()
    return records


def _blocks(module, records, names, manifest):
    """Retain the exact declaration text and record its digest at the upstream source location."""
    result = []
    for name in names:
        text = records[name]
        manifest[f"{module}:{name}"] = hashlib.sha256(text.encode()).hexdigest()
        result.append(text)
    return "\n\n".join(result) + "\n\n"



def numerical_core(upstream, manifest):
    """Share the exact released integer checker with geometric and first-seed consumers."""
    core = ('set_option autoImplicit false\nlocal notation "ℕ" => Nat\n'
            'local notation "I6" => Sum (Fin 3) (Fin 3)\nnamespace NoFourMUBs.KernelAtlas\n'
            'noncomputable section\n\n')
    for module, selected in GENERIC.items():
        core += _blocks(module, declarations(source_text(upstream, module)), selected.split(), manifest)
    return core + "end\nend NoFourMUBs.KernelAtlas\n"


def project(upstream: Path, destination: Path) -> None:
    """Keep all 975 inputs to binL under their published names and verify each block's provenance."""
    package = destination / "KernelAtlas"
    output = package / "SC175Replay"
    output.mkdir(parents=True, exist_ok=True)
    manifest = {}

    (output / "Numerics.lean").write_text(numerical_core(upstream, manifest))
    data = ('import KernelAtlas.SC175Replay.Numerics\n\nset_option autoImplicit false\nlocal notation "ℕ" => Nat\n'
            'namespace NoFourMUBs.KernelAtlas.X.SC175\nopen NoFourMUBs.KernelAtlas\n\n')
    for module in ["X/SC175/Data", "X/SC175/T2Data", "X/SC175/L2Data"]:
        records = declarations(source_text(upstream, module))
        if module.endswith("/Data"):
            names = [n for n in records if n == "cfg" or re.fullmatch(r"T[1-5]_\d+|L[1-5]", n)]
        elif module.endswith("/T2Data"):
            names = ["tcfg2", "t2cfg"]
        else:
            names = [n for n in records if n in ["labs2", "labT2"] or n.startswith("lT_")]
        data += _blocks(module, records, names, manifest)
    if len(manifest) != 975:
        raise ValueError("unexpected numerical declaration closure for the pinned release")
    (output / "Data.lean").write_text(data + "end NoFourMUBs.KernelAtlas.X.SC175\n")
    (package / "Pack.lean").write_text(source_text(upstream, "Pack"))
    (destination / "declaration-source-sha256.json").write_text(json.dumps(manifest, indent=2) + "\n")
