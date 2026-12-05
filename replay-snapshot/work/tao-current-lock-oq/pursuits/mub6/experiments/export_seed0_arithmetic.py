"""Generate a bounded kernel replay of the original 144 first-seed physical checks."""

import argparse
import ast
import hashlib
import json
import re
import tarfile
from pathlib import Path

from project_sc175_arithmetic import declarations, numerical_core


def sha(data):
    return hashlib.sha256(data).hexdigest()


def root_source(repo):
    archive = repo / "pursuits/mub6/formalization/20261203-handover.tar.gz"
    with tarfile.open(archive, "r:gz") as packed:
        entry = next(
            m
            for m in packed
            if m.name.removeprefix("./") == "joint/MUB6Joint/HintSeedData.lean"
        )
        source = packed.extractfile(entry).read()
    if (
        sha(source)
        != "c1b35dfda8ea5166c947e8eafaf3163e6a70acb73cd17ddff6f5be5e78d78e9d"
    ):
        raise ValueError("the first-seed checker data differ from the checked handover")
    return source.decode()


def namespace(name, body, opens=""):
    return "\n".join([f"namespace {name}", opens, "", body, "", f"end {name}", ""])


def support(repo, upstream, output):
    oq = repo / "QatlibOpenQuestions/OpenQuestions/MUB6"
    joint = repo / "pursuits/mub6/formalization/joint/MUB6Joint"
    scope = "QatlibOpenQuestions.MUB6."
    module = output / "MUB6Joint/FirstArithmetic"
    module.mkdir(parents=True)
    generic = output / "KernelAtlas/SC175Replay"
    generic.mkdir(parents=True)
    (generic / "Numerics.lean").write_text(numerical_core(upstream, {}))
    hashes = {}

    def selected(source, name, identifiers):
        decls = declarations(source)
        bodies = []
        for identifier in identifiers:
            body = decls[identifier]
            if source.count(body) != 1:
                raise ValueError(f"ambiguous {name}:{identifier}")
            hashes[f"{name}:{identifier}"] = sha(body.encode())
            bodies.append(body)
        return "\n\n".join(bodies)

    def local(name, ns, ids, opens=""):
        src = oq / (name + ".lean")
        return namespace(
            scope + ns, selected(src.read_text(), src.name, ids.split()), opens
        )

    labels = "\n".join(
        [
            "import Mathlib.Algebra.BigOperators.Fin",
            "import Mathlib.LinearAlgebra.Matrix.Notation",
            "import Mathlib.Data.Rat.Defs",
            "",
            "set_option autoImplicit false",
            "set_option maxRecDepth 100000",
            "",
            local("StageCLabelPair", "StageCSupport", "PhaseLabel"),
            local("Seed0PhaseLabels", "Seed0Support", "rawLabels label"),
            local("StageCTerminalLabels", "StageCTerminal", "digit"),
            local(
                "StageCRefinedLabels",
                "StageCRefinedLabels",
                "offsets defect accepts",
                "open StageCTerminal",
            ),
            local("StageCRefinedTree", "StageCRefinedTree", "Ticks Tree slot"),
            local(
                "Seed0RefinedCover",
                "Seed0RefinedCover",
                "test block branch catalog",
                "open StageCRefinedTree StageCRefinedLabels Seed0Support",
            ),
            local(
                "Seed0HintOwner",
                "Seed0HintOwner",
                "same tagged",
                "open StageCRefinedTree Seed0RefinedCover",
            ),
        ]
    )
    (module / "Labels.lean").write_text(labels)
    header = (
        "import KernelAtlas.SC175Replay.Numerics\nimport MUB6Joint.FirstArithmetic.Labels\n"
        "import Lean.Elab.Command\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n"
        "noncomputable section\n"
    )
    raw = root_source(repo)
    ids = [
        key
        for key in declarations(raw)
        if key == "cfg" or re.fullmatch(r"T[1-5]_\d+|L[1-5]", key)
    ]
    if len(ids) != 66:
        raise ValueError("the first-seed checker has a different root layout")
    body = selected(raw, "HintSeedData.lean", ids)
    tangent = joint / "HintTangentData.lean"
    body += "\n\n" + selected(tangent.read_text(), tangent.name, ["tcfg2", "t2cfg"])
    (module / "Data.lean").write_text(
        header
        + namespace(
            "NoFourMUBs.KernelAtlas.Seed0Check", body, "open NoFourMUBs.KernelAtlas"
        )
        + "end\n"
    )
    owners = joint / "HintOwners.lean"
    body = selected(owners.read_text(), owners.name, ["ticks", "hinted"])
    opens = "open NoFourMUBs.KernelAtlas QatlibOpenQuestions.MUB6\nopen QatlibOpenQuestions.MUB6.StageCRefinedTree"
    (module / "Owners.lean").write_text(
        header + namespace("MUB6Joint.HintOwners", body, opens) + "end\n"
    )
    steps = (joint / "HintSteps.lean").read_text()
    (module / "Steps.lean").write_text(
        steps.replace(
            "import KernelAtlas.Tangent2L",
            "import MUB6Joint.FirstArithmetic.Data\nimport Lean.Elab.Command",
        )
    )
    return hashes


def checked_suffixes(block, words):
    suffixes = block.splitlines()
    stop = len(words)
    if suffixes[0] != f"private def suffix{stop} : List ℕ := []":
        raise ValueError("the terminal suffix is invalid")
    for line in suffixes[1:]:
        match = re.fullmatch(
            r"private def suffix(\d+) : List ℕ := (\[.*\]) \+\+ suffix(\d+)", line
        )
        if match is None:
            raise ValueError("unexpected first-seed suffix declaration")
        begin, end = int(match[1]), int(match[3])
        if (
            end != stop
            or not 0 < end - begin <= 256
            or ast.literal_eval(match[2]) != words[begin:end]
        ):
            raise ValueError("the literal differs from the original first-seed digits")
        stop = begin
    if stop:
        raise ValueError("the root leaves an unchecked prefix")
    return "\n".join(x.removeprefix("private ") for x in suffixes)


def emit_cell(output, source, name, words):
    a, b = map(int, name[4:].split("_"))
    module = "MUB6Joint.Seed0Native." + name
    header = (
        "import MUB6Joint.FirstArithmetic.Steps\nimport MUB6Joint.FirstArithmetic.Owners\n"
        "import Lean.Util.CollectAxioms\n\n"
    )
    body = source[source.index("set_option autoImplicit") :]
    statement = f"theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_{a} T2_{b} L3 L4 L5 hints = true"
    if (
        statement not in body
        or f"namespace {module}\n" not in body
        or body.count("def hints : List ℕ :=") != 1
    ):
        raise ValueError(f"unexpected published decision in {name}")
    target = output / "MUB6Joint/Seed0Native" / (name + ".lean")
    target.parent.mkdir(parents=True, exist_ok=True)
    if "private def suffix" not in body:
        literal = re.search(r"def hints : List ℕ := (\[.*\])", body)
        if literal is None or ast.literal_eval(literal[1]) != words:
            raise ValueError(f"the original decision in {name} uses different hints")
        target.write_text(header + body)
        return
    folder = output / "MUB6Joint/FirstArithmetic/Parts" / name
    folder.mkdir(parents=True)
    start = body.index("private theorem prepend")
    lo = body.index("private def suffix")
    hi = body.index("\n\n", lo)
    end = body.index("def hints : List ℕ :=")
    prefix = body[:start]
    close = f"\nend {module}\n"
    suffixes = checked_suffixes(body[lo:hi], words)
    (folder / "Data.lean").write_text(header + prefix + suffixes + "\n" + close)
    proofs = body[start:lo] + body[hi:end].lstrip("\n")
    pieces = [
        v
        for v in re.split(
            r"(?=^private (?:theorem|noncomputable def) )", proofs, flags=re.M
        )
        if v.strip()
    ]
    if "".join(pieces) != proofs:
        raise ValueError(f"incomplete physical proof in {name}")
    chunks, current, size = [], [], 0
    primitive = re.compile(
        r"theorem (ok_[^ ]+) : (.+) suffix(\d+) = some suffix(\d+) := by decide \+kernel\n\n"
    )
    for piece in pieces:
        text = piece.removeprefix("private ")
        match = primitive.fullmatch(text)
        if match:
            label, call, lo, hi = match[1], match[2], int(match[3]), int(match[4])
            if not 0 <= hi - lo <= 256:
                raise ValueError(f"unbounded primitive in {name}")
            text = (
                f"theorem {label} : {call} suffix{lo} = some suffix{hi} := by\n  first\n"
                f"  | exact (show ∀ tail : List ℕ, {call} ({words[lo:hi]} ++ tail) = some tail from by\n"
                f"      intro tail\n      rfl) suffix{hi}\n  | decide +kernel\n\n"
            )
        if current and (size > 52000 or len(current) >= 92):
            chunks.append(current)
            current, size = [], 0
        current.append(text)
        size += len(text)
    chunks.append(current)
    previous = "Data"
    imports = "import MUB6Joint.FirstArithmetic.Parts." + name + "."
    for index, declarations in enumerate(chunks):
        part = f"Part{index:03}"
        (folder / (part + ".lean")).write_text(
            imports + previous + "\n\n" + prefix + "".join(declarations) + close
        )
        previous = part
    target.write_text(imports + previous + "\n\n" + prefix + body[end:])


def write_whole(slabs, output, names):
    """Reuse the original finite case split at the two root lists of the complete tree."""
    original = (slabs / "Whole.lean").read_bytes()
    if sha(original) != "23cc880993c08801d6e8abafef05f8c5ea633336a66660c5e931c14245720d2b":
        raise ValueError("the first-seed root assembly differs from the fixed source")
    source = original.decode()
    start = source.index("  intro c₁ h₁ c₂ h₂")
    end = source.index("/-- The original continuous", start)
    imports = "\n".join("import MUB6Joint.Seed0Native." + name for name in sorted(names))
    header = """
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
namespace MUB6Joint.Seed0Native
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

/-- The complete 326422-word tree accepts the physical first-seed label predicate on the published root lists. -/
theorem integer_checks : ∀ c₁ ∈ L1, ∀ c₂ ∈ L2, ∃ hs, subL cfg t2cfg MUB6Joint.HintOwners.hinted c₁ c₂ L3 L4 L5 hs = true := by
"""
    audit = """#print axioms integer_checks
run_cmd do
  for ax in ← Lean.collectAxioms ``integer_checks do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.Seed0Native
"""
    (output / "MUB6Joint/FirstArithmetic/Whole.lean").write_text(imports + header + source[start:end] + audit)


def export(repo, upstream, slabs, output, cells):
    digest = hashlib.sha256()
    selected = set(cells)
    if any(not (0 <= a < 12 and 0 <= b < 12) for a, b in selected):
        raise ValueError("slab indices range from 0 through 11")
    all_words = {}
    for a in range(12):
        for b in range(12):
            data = (slabs / f"native-{a:02}-{b:02}.json").read_bytes()
            digest.update(len(data).to_bytes(8, "big"))
            digest.update(data)
            if not selected or (a, b) in selected:
                all_words[f"Slab{a:02}_{b:02}"] = json.loads(data)
    if (
        digest.hexdigest()
        != "4ead2e5143f0aa529e4a7c1927bd67fae6954a20a548319bef264e52a4130203"
    ):
        raise ValueError("the published first-seed streams do not match the frozen set")
    output.mkdir(parents=True, exist_ok=False)
    hashes = support(repo, upstream, output)
    for name, words in all_words.items():
        emit_cell(output, (slabs / (name + ".lean")).read_text(), name, words)
    if len(all_words) == 144:
        write_whole(slabs, output, all_words)
    config = repo / "pursuits/mub6/sources/no-four-mubs/port-435/lake-manifest.json"
    manifest = json.loads(config.read_bytes())
    manifest["name"] = "Mub6FirstTreeArithmetic"
    manifest["packages"] = [
        p for p in manifest["packages"] if p["name"] != "hadamard6_formal"
    ]
    (output / "lake-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    (output / "lean-toolchain").write_bytes((repo / "lean-toolchain").read_bytes())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    (output / "lakefile.toml").write_text(
        'name = "Mub6FirstTreeArithmetic"\nplatformIndependent = true\nallowNonModules = true\n[leanOptions]\n'
        'autoImplicit = false\n[[require]]\nname = "mathlib"\ngit = "'
        + mathlib["url"]
        + '"\nrev = "'
        + mathlib["rev"]
        + '"\n[[lean_lib]]\nname = "KernelAtlas"\n[[lean_lib]]\nname = "MUB6Joint"\n'
    )
    return hashes


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("upstream", type=Path)
    cli.add_argument(
        "slabs",
        type=Path,
        help="output of the first-seed hint generator with --split-after 257",
    )
    cli.add_argument("output", type=Path, help="new standalone package")
    cli.add_argument("--cell", type=int, nargs=2, action="append", default=[])
    args = cli.parse_args()
    export(
        Path(__file__).resolve().parents[3],
        args.upstream,
        args.slabs,
        args.output,
        map(tuple, args.cell),
    )
