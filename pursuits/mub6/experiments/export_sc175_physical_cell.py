"""Generate a kernel proof of an actual SC175 subL decision against the original packed hint declaration."""

import argparse
from fractions import Fraction
from pathlib import Path
import re
import shutil
import subprocess
import sys

from export_sc175_hint_parts import HELPER, NAMESPACE, released_words, traversal_cuts, write_parts
from export_seed0_native_hints import hint_boundaries, lean_slab_parts
from project_sc175_arithmetic import RELEASE, project, source_text


def physical_source(a, b, words, cuts, children, release):
    """Specialize the shared five-dimensional traversal to the original SC175 leaf checker."""
    cell, replay = f"Cell{a:02}_{b:02}", f"Replay{a:02}_{b:02}"
    proof = lean_slab_parts(a, b, words, cuts, children, 257)
    proof = proof.replace(f"MUB6Joint.Seed0Native.Slab{a:02}_{b:02}", f"{NAMESPACE}.{replay}")
    proof = proof.replace("import MUB6Joint.HintOwners\nimport MUB6Joint.HintTangentData",
                          f"import KernelAtlas.X.SC175.L2Data\nimport KernelAtlas.X.SC175.HintData.{cell}")
    proof = proof.replace("MUB6Joint.HintSteps", "KernelAtlas.X.SC175.ReplaySteps")
    proof = proof.replace("NoFourMUBs.KernelAtlas.Seed0Check", NAMESPACE)
    proof = proof.replace("MUB6Joint.HintOwners.hinted", "(leafLH labs2 labT2 408)")
    if "MUB6Joint" in proof:
        raise ValueError("the physical proof still contains a first-seed parameter")
    first = proof.index("private def suffix")
    end = proof.index("\n\n", first)
    proof = (proof[:first] + proof[end+2:]).replace("def hints : List ℕ := suffix0\n\n", "")
    rule = re.search(rf"^(theorem sub2_{a}_{b} : .+) := by decide \+kernel$", release, re.M)
    if rule is None:
        raise ValueError(f"missing original checker statement for {cell}")
    proof += "\n".join(["", f"namespace {NAMESPACE}", "open NoFourMUBs.KernelAtlas", rule[1] + " := by",
                        f"  rw [{replay}.original]", f"  exact {replay}.checked", f"#print axioms sub2_{a}_{b}",
                        "run_cmd do", f"  for ax in ← Lean.collectAxioms ``sub2_{a}_{b} do",
                        "    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do",
                        '      throwError "unexpected axiom {ax}"', f"end {NAMESPACE}", ""])
    return proof


def physical_parts(root, a, b, words, proof, *, explicit_command_import=False):
    """Check short runs on a symbolic untouched tail and combine them at their exact original suffixes."""
    cell = f"Cell{a:02}_{b:02}"
    scope = f"{NAMESPACE}.Replay{a:02}_{b:02}"
    prefix = "KernelAtlas.X.SC175.PhysicalParts." + cell
    parts = root / "PhysicalParts" / cell
    parts.mkdir(parents=True, exist_ok=True)
    start = proof.index("private theorem prepend")
    stop = proof.index("/-- Every original top-level bin accepts")
    header = proof[:start]
    header = header.replace("import KernelAtlas.X.SC175.L2Data", "import KernelAtlas.SC175Replay.Data")
    header = header.replace("import KernelAtlas.Tangent2L\n", "")
    i = header.index("set_option autoImplicit")
    options = 'local notation "ℕ" => Nat\n' + header[i:]
    imports = header[:i]
    declarations = re.split(r"(?=^private (?:theorem |noncomputable def ))", proof[start:stop], flags=re.M)
    declarations = [d for d in declarations if d.strip()]
    if "".join(declarations) != proof[start:stop] or not declarations[-1].startswith("private theorem ok_root :"):
        raise ValueError("unexpected traversal proof structure")
    primitive = re.compile(r"theorem (ok_[^ ]+) : (.+) suffix(\d+) = some suffix(\d+) := by decide \+kernel\n\n")
    blocks, group, chars = [], [], 0
    for decl in declarations:
        text = decl.removeprefix("private ")
        match = primitive.fullmatch(text)
        if match:
            label, run, lo, hi = match[1], match[2], int(match[3]), int(match[4])
            if not 0 <= hi-lo <= 256:
                raise ValueError(f"primitive exceeds its original certified digit block: {label}")
            text = (f"theorem {label} : {run} suffix{lo} = some suffix{hi} := by\n"
                    f"  first\n  | exact (show ∀ tail : List ℕ, {run} ({words[lo:hi]} ++ tail) = some tail from by\n"
                    f"      intro tail\n      rfl) suffix{hi}\n  | decide +kernel\n\n")
        if group and (chars > 52000 or len(group) >= 92):
            blocks.append(group)
            group, chars = [], 0
        group.append(text)
        chars += len(text)
    blocks.append(group)
    command_import = "import Lean.Elab.Command\n" if explicit_command_import else ""
    for index, block in enumerate(blocks):
        name = f"Part{index:03}"
        (parts / f"{name}.lean").write_text(command_import + imports + options + "".join(block) + f"end {scope}\n")
        imports = f"import {prefix}.{name}\n\n"
    (root / "Subslabs").mkdir(exist_ok=True)
    (root / "Subslabs" / f"{cell}.lean").write_text(command_import + imports + options + proof[stop:])


def direct_cell(root, a, b, release):
    """Keep the short released hint declaration and its original kernel decision together."""
    decl = f"hs_{a}_{b}"
    name = f"sub2_{a}_{b}"
    block = re.search(rf"^noncomputable def {decl} : [^\n]+\n\nset_option maxHeartbeats 0 in\n"
                      rf"theorem {name} : [^\n]+ := by decide \+kernel\n", release, re.M)
    if not block:
        raise ValueError(f"missing released decision {name}")
    header = release[release.index("namespace " + NAMESPACE):release.index("noncomputable def hs_")]
    qualified = f"{NAMESPACE}.{name}"
    lines = ["import Lean.Elab.Command", "import KernelAtlas.SC175Replay.Data", "import KernelAtlas.Pack",
             "import Lean.Util.CollectAxioms", "", 'local notation "ℕ" => Nat',
             header + block[0], f"end {NAMESPACE}", "", f"#print axioms {qualified}", "run_cmd do",
             f"  for ax in ← Lean.collectAxioms ``{qualified} do",
             "    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do",
             '      throwError "unexpected axiom {ax}"', ""]
    target = root / "Subslabs" / f"Cell{a:02}_{b:02}.lean"
    target.parent.mkdir(exist_ok=True)
    target.write_text("\n".join(lines))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("upstream", type=Path, help="checkout of the pinned full NoFourMUBs sources")
    cli.add_argument("output", type=Path, help="new standalone project directory")
    cli.add_argument("--cell", type=int, nargs=2, metavar=("A", "B"), action="append", required=True)
    cli.add_argument("--direct", action="store_true",
                     help="use the original single kernel decision for every selected short cell")
    cli.add_argument("--explicit-command-import", action="store_true",
                     help="reproduce segmented physical modules that import command elaboration directly")
    args = cli.parse_args()
    upstream = args.upstream.resolve()
    if any(not (0 <= a < 12 and 0 <= b < 12) for a, b in args.cell):
        raise ValueError("cell indices range from zero through eleven")
    git = ["git", "-C", str(upstream)]
    if subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip() != RELEASE:
        raise ValueError("different NoFourMUBs release")
    subprocess.run([*git, "diff", "--exit-code", RELEASE, "--", "kernel_atlas/generators"], check=True)
    args.output.mkdir(exist_ok=False, parents=True)
    project(upstream, args.output)
    root = args.output / "KernelAtlas/X/SC175"
    root.mkdir(parents=True)
    for helper in [HELPER, HELPER.with_name("ReplaySteps.lean")]:
        shutil.copy2(helper, root / helper.name)
    shutil.copy2(Path(__file__).resolve().parents[3] / "lean-toolchain", args.output / "lean-toolchain")
    (args.output / "lakefile.toml").write_text('name = "Mub6LightReplay"\ndefaultTargets = ["KernelAtlas"]\n'
                                              '[[lean_lib]]\nname = "KernelAtlas"\n')
    if args.direct:
        for a, b in args.cell:
            direct_cell(root, a, b, source_text(upstream, f"X/SC175/H2Slab{a:02}"))
        return
    sys.path.insert(0, str(upstream / "kernel_atlas/generators"))
    import x_stagec as stage
    cd = stage.SS.checker_data(stage.x_data(Fraction(175002, 1000000), Fraction(2501, 100000), Fraction(12606, 100000)))
    for a, b in args.cell:
        release = source_text(upstream, f"X/SC175/H2Slab{a:02}")
        decl, width, packed, words = released_words(release, a, b, stage.kpack.split_text)
        cuts, children = traversal_cuts(cd, stage, a, b, words)
        offsets = hint_boundaries(cuts, children, 257)
        write_parts(root, a, b, decl, width, packed, words, offsets, stage.kpack.split_text)
        proof = physical_source(a, b, words, cuts, children, release)
        physical_parts(root, a, b, words, proof, explicit_command_import=args.explicit_command_import)
        print(f"Cell{a:02}_{b:02}: {len(words)} original hints, sub2_{a}_{b} on the released phase tree")


if __name__ == "__main__":
    main()
