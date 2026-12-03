"""Merge checked fallback directions and physical label indices into the source binL stream."""

import argparse
from collections import Counter
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
import sys

import numpy as np

from check_atlas_tangent_norms import read_atlas
from check_seed0_hinted_cover import GEOMETRY, Labels, UPSTREAM, pack, physical_parameters
from export_first_hc1_input_check import released_record_inputs
from export_seed0_hinted_labels import DIGEST


def load_slabs(directory):
    slabs = {}
    digest = hashlib.sha256()
    for a, b in itertools.product(range(12), repeat=2):
        data = (directory / f"slab-{a:02}-{b:02}.json").read_bytes()
        digest.update(len(data).to_bytes(8, "big"))
        digest.update(data)
        hints, items = json.loads(data)
        slabs[a, b] = hints, dict(items)
    if digest.hexdigest() != DIGEST:
        raise ValueError("different input witness streams")
    return slabs


def rewrite(cd, slab, stored, refined, labels, g, subdivisions=None):
    """Follow the same depth-first CT traversal and replace the terminal hint at its consumed position."""
    stream, leaves = stored
    result = stream.copy()
    seen = set()
    counts = Counter()
    pos = 0
    par, tc, t2, w0 = (cd[k] for k in ("par", "tc", "t2", "W0"))

    def visit(depth, nodes):
        nonlocal pos
        rows = [w0] + [n[1] for n in nodes]
        acc = [sum(column) for column in zip(*rows)]
        if g.KB.reject(par, depth, acc):
            counts["direct"] += 1
            return
        cursor = pos
        h = stream[cursor]
        pos += 1
        info = None
        if h % 4 in (1, 2):
            info = g.KT2.bin_data(par, tc, rows)
            if g.KL2.tang2(par, t2, depth, h, info):
                counts["scalar" if h % 4 == 1 else "linear"] += 1
                return
        if depth:
            counts["subdivided_in_tree"] += 1
            child_cuts = [pos]
            for children in itertools.product(*[(n[2], n[3]) for n in nodes]):
                visit(depth - 1, children)
                child_cuts.append(pos)
            if subdivisions is not None and pos-cursor > 256:
                subdivisions[depth,cursor,pos] = child_cuts
            return
        ticks = np.array([n[0] for n in nodes], dtype=np.int64)
        code = pack(ticks)
        owner = leaves[code]
        if code in seen:
            raise ValueError("terminal address reached twice")
        seen.add(code)
        if isinstance(owner, dict):
            candidate = owner["tangent"]
            if info is None:
                info = g.KT2.bin_data(par, tc, rows)
            if candidate % 4 != 2 or not g.KL2.tang2(par, t2, 0, candidate, info):
                raise ValueError(f"failed additional tangent comparison at {code}")
            result[cursor] = candidate
            counts["extra_linear"] += 1
        else:
            labels.check_tree(ticks, owner)
            if type(owner) is int:
                index = owner
                counts["label"] += 1
            else:
                index = 741 + refined[code]
                counts["refined"] += 1
            result[cursor] = 4*index + 3

    a, b = slab
    roots = cd["R5"]
    cuts = [0]
    for third in roots[2]:
        for fourth, fifth in itertools.product(*roots[3:]):
            visit(3, (roots[0][a], roots[1][b], third, fourth, fifth))
            cuts.append(pos)
    if pos != len(result) or seen != leaves.keys():
        raise ValueError(f"unconsumed hints or terminal assignments in {slab}")
    return result, counts, cuts


def lean_slab(a, b, hints):
    module = f"Slab{a:02}_{b:02}"
    return "\n".join([
        "import MUB6Joint.HintOwners", "import MUB6Joint.HintTangentData", "import KernelAtlas.Tangent2L",
        "import Lean.Util.CollectAxioms", "", "set_option autoImplicit false", "set_option maxRecDepth 100000",
        f"namespace MUB6Joint.Seed0Native.{module}", "open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check",
        "", "def hints : List ℕ := [" + ", ".join(map(str, hints)) + "]", "",
        "set_option maxHeartbeats 0 in",
        "/-- Complete integer check of one sub-slab at the exact published seed-zero input. -/",
        f"theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_{a} T2_{b} L3 L4 L5 hints = true := by",
        "  decide +kernel", "", "#print axioms checked", "run_cmd do",
        "  for ax in ← Lean.collectAxioms ``checked do",
        '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"',
        "", f"end MUB6Joint.Seed0Native.{module}", "",
    ])


def hint_boundaries(cuts, subdivisions, split_after):
    """Find the original hint suffixes used when composing the five-dimensional traversal."""
    boundaries = set()

    def split_inside(first, last):
        return subdivisions is not None and last - first >= split_after

    def inner_cuts(depth, first, last):
        boundaries.update((first, last))
        if depth == 0 or last - first <= 256:
            return
        children = subdivisions[depth, first, last]
        if len(children) != 33 or children[0] != first + 1 or children[-1] != last or children != sorted(children):
            raise ValueError("bad binary subtree hint boundaries")
        for lo, hi in zip(children, children[1:]):
            inner_cuts(depth - 1, lo, hi)

    def partition(n, start, cells):
        first, last = cuts[start], cuts[start + cells]
        if n and (last - first <= 256 or n == 3):
            boundaries.update((first, last))
            if n == 3 and split_inside(first, last):
                inner_cuts(3, first, last)
            return
        for j in range(12):
            partition(n + 1, start + j * (cells // 12), cells // 12)

    partition(0, 0, 12**3)
    return sorted(boundaries)


def lean_slab_parts(a, b, hints, cuts, subdivisions=None, split_after=1536):
    """Compose short source runs for dense bins, checking each run against its actual remaining suffix."""
    name = f"Slab{a:02}_{b:02}"
    if (
        len(cuts) != 12**3 + 1
        or cuts[0] != 0
        or cuts[-1] != len(hints)
        or sorted(cuts) != cuts
    ):
        raise ValueError("invalid source-bin stream boundaries")
    lines = [
        "import MUB6Joint.HintOwners",
        "import MUB6Joint.HintTangentData",
        "import KernelAtlas.Tangent2L",
        "import Lean.Util.CollectAxioms",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0",
        f"namespace MUB6Joint.Seed0Native.{name}",
        "open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check",
        "",
        "private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}",
        "    (first : f v start = some next) (rest : allH vs f next = some final) :",
        "    allH (v::vs) f start = some final := by",
        "  change (f v start).bind (allH vs f) = some final",
        "  rw [first]",
        "  exact rest",
        "",
    ]

    def split_inside(first, last):
        return subdivisions is not None and last - first >= split_after

    if any(split_inside(lo,hi) for lo,hi in zip(cuts,cuts[1:])):
        lines.insert(0, "import MUB6Joint.HintSteps")

    def join_children(names, cuts, level=0):
        """Follow the five nested Option.bind calls at their exact input suffixes."""
        if len(names) == 1:
            return ["exact " + names[0]]
        half = len(names) // 2
        steps = ["kidsH", "h2H", "h3H", "h4H", "h5H"]
        proof = ["unfold " + steps[level],
                 f"apply MUB6Joint.HintSteps.bind_some (mid := suffix{cuts[half]})"]
        for child_names, child_cuts in [(names[:half], cuts[:half+1]),
                                         (names[half:], cuts[half:])]:
            first, *rest = join_children(child_names, child_cuts, level+1)
            proof.append("· " + first)
            proof.extend("  " + line for line in rest)
        return proof

    ordered = hint_boundaries(cuts, subdivisions, split_after)
    lines.append(f"private def suffix{ordered[-1]} : List ℕ := []")
    for start, stop in reversed(list(zip(ordered, ordered[1:]))):
        words = ", ".join(map(str, hints[start:stop]))
        lines.append(f"private def suffix{start} : List ℕ := [{words}] ++ suffix{stop}")
    lines.append("")

    def inner(tag, depth, nodes, first, last):
        acc = "cfg.W0"
        for v in nodes:
            acc = f"({acc}.add {v}.v)"
        run = f"binL cfg t2cfg MUB6Joint.HintOwners.hinted {depth} {acc} " + " ".join(nodes)
        stmt = f"private theorem ok_{tag} : {run} suffix{first} = some suffix{last} := by"
        if depth == 0 or last-first <= 256:
            lines.extend([stmt+" decide +kernel", ""])
            return
        children = subdivisions[depth,first,last]
        names = []
        for j,bits in enumerate(itertools.product(("l","r"),repeat=5)):
            name = f"{tag}_b{j}"
            names.append("ok_"+name)
            inner(name, depth-1, [v+"."+b for v,b in zip(nodes,bits)], children[j], children[j+1])
        lines.extend([stmt, "  apply MUB6Joint.HintSteps.descend", "  · decide +kernel", "  · decide +kernel",
            f"  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted {depth-1}) " +
            " ".join(nodes) + f" suffix{first+1} = some suffix{last}",
            *("    " + step for step in join_children(names, children)), ""])

    def emit(path, start, cells):
        tag = "root" + "".join(f"_{v}" for v in path)
        n = len(path)
        parent = "root" + "".join(f"_{v}" for v in path[:-1])
        depth = n + 2
        check = (
            f"run_{parent} T{depth}_{path[-1]}"
            if n
            else "top3L cfg t2cfg MUB6Joint.HintOwners.hinted "
            + f"((cfg.W0.add T1_{a}.v).add T2_{b}.v) T1_{a} T2_{b} L3 L4 L5"
        )
        first, last = cuts[start], cuts[start + cells]
        if n == 3 and split_inside(first,last):
            nodes = [f"T1_{a}",f"T2_{b}"]+[f"T{i+3}_{v}" for i,v in enumerate(path)]
            inner(tag,3,nodes,first,last)
            return tag
        if n and (last - first <= 256 or n == 3):
            lines.extend(
                [
                    f"private theorem ok_{tag} : {check} suffix{first} = some suffix{last} := by decide +kernel",
                    "",
                ]
            )
            return tag
        roots = [f"T1_{a}", f"T2_{b}"] + [f"T{i + 3}_{v}" for i, v in enumerate(path)]
        acc = "cfg.W0"
        for root in [*roots, "v"]:
            acc = f"({acc}.add {root}.v)"
        head = ["top4L", "top5L", "binL"][n] + " cfg t2cfg MUB6Joint.HintOwners.hinted"
        if n == 2:
            head += " 3"
        expr = " ".join([head, acc, *roots, "v", *["L4 L5", "L5", ""][n].split()])
        lines.extend(
            [
                f"private noncomputable def run_{tag} (v : CT) : List ℕ → Option (List ℕ) :=",
                f"  {expr}",
                "",
            ]
        )
        children = [
            emit((*path, j), start + j * (cells // 12), cells // 12) for j in range(12)
        ]
        lines.extend(
            [
                f"private theorem ok_{tag} : {check} suffix{first} = some suffix{last} := by",
                f"  have h12 : allH [] run_{tag} suffix{last} = some suffix{last} := rfl",
            ]
        )
        lines.extend(
            f"  have h{j} := prepend (f := run_{tag}) ok_{children[j]} h{j + 1}"
            for j in reversed(range(12))
        )
        lines.extend(["  exact h0", ""])
        return tag

    emit((), 0, 12**3)
    lines.extend(
        [
            "def hints : List ℕ := suffix0",
            "",
            "/-- Every original top-level bin accepts its portion of the source hint stream. -/",
            f"theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_{a} T2_{b} L3 L4 L5 hints = true :=",
            "  congrArg Option.isSome ok_root",
            "",
            "#print axioms checked",
            "run_cmd do",
            "  for ax in ← Lean.collectAxioms ``checked do",
            '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"',
            "",
            f"end MUB6Joint.Seed0Native.{name}",
            "",
        ]
    )
    return "\n".join(lines)


def lean_cover():
    names = [f"Slab{a:02}_{b:02}" for a, b in itertools.product(range(12), repeat=2)]
    alternatives = " | ".join(["rfl"] * 12)
    proofs = ", ".join(f"⟨_, {name}.checked⟩" for name in names)
    return "\n".join([
        *(f"import MUB6Joint.Seed0Native.{name}" for name in names), "import MUB6Joint.HintCover",
        "import Lean.Util.CollectAxioms", "", "set_option autoImplicit false", "set_option maxRecDepth 100000",
        "namespace MUB6Joint.Seed0Native", "open Hadamard6 NoFourMUBs NoFourMUBs.StageC",
        "open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check", "",
        "/-- The 144 separately checked integer witnesses exhaust both source coordinate lists. -/",
        "theorem all_checks : HintCover.Checks := by",
        "  intro c₁ h₁ c₂ h₂",
        "  simp only [L1, List.mem_cons, List.mem_nil_iff, or_false] at h₁",
        "  simp only [L2, List.mem_cons, List.mem_nil_iff, or_false] at h₂",
        f"  rcases h₁ with {alternatives} <;> rcases h₂ with {alternatives}", f"  exacts [{proofs}]", "",
        "/-- The original continuous tree cover at the actual first-seed input. -/",
        "theorem full_cover (β : I6 → ℝ) (h0 : β j0 = 0) (cube : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :",
        "    ∃ (u : I6 → ℝ) (a : ℝ), u j0 = 0 ∧ 0 ≤ a ∧ (∀ j, |β j-u j| ≤ a) ∧",
        "      ((∀ δ, Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar δ →",
        "        LeafRej ((1/(2*Real.pi)) • Pmat tab.pq) δ u a) ∨ HintOwners.Labelled u a) :=",
        "  HintCover.closed all_checks β h0 cube", "", "#print axioms full_cover", "run_cmd do",
        "  for ax in ← Lean.collectAxioms ``full_cover do",
        '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"',
        "end MUB6Joint.Seed0Native", "",
    ])


def export(upstream, directory, output, lean=False, split_after=1536):
    if split_after < 257:
        raise ValueError("binary child positions are recorded for intervals longer than 256 words")
    if subprocess.check_output(["git", "-C", upstream, "rev-parse", "HEAD"], text=True).strip() != UPSTREAM:
        raise ValueError("unexpected NoFourMUBS release")
    subprocess.run(["git", "-C", upstream, "diff", "--quiet", "HEAD", "--", "kernel_atlas/generators", "proof/atlas"], check=True)
    sys.path.insert(0, str(upstream / "kernel_atlas/generators"))
    import seed_stagec as g

    slabs = load_slabs(directory)
    refined = sorted(u for _, leaves in slabs.values() for u, v in leaves.items() if isinstance(v, list))
    if len(refined) != len(set(refined)) or len(refined) != 14:
        raise ValueError("wrong refinement catalogue")
    index = {u: j for j, u in enumerate(refined)}
    _, args = released_record_inputs()
    cd = physical_parameters(g, read_atlas()[0], args, None)
    with gzip.open(GEOMETRY, "rt") as f:
        labels = Labels(json.load(f)["labels"])
    output.mkdir(parents=True, exist_ok=True)
    totals = Counter()
    digest = hashlib.sha256()
    for (a, b), stored in slabs.items():
        subdivisions = {}
        stream, counts, cuts = rewrite(cd, (a, b), stored, index, labels, g, subdivisions)
        data = json.dumps(stream, separators=(",", ":")).encode()
        digest.update(len(data).to_bytes(8, "big"))
        digest.update(data)
        (output / f"native-{a:02}-{b:02}.json").write_bytes(data)
        if lean:
            (output / f"Slab{a:02}_{b:02}.lean").write_text(
                lean_slab_parts(a, b, stream, cuts, subdivisions, split_after)
                if len(stream) >= min(1025, split_after) else lean_slab(a, b, stream))
        totals.update(counts)
    if lean:
        (output / "Whole.lean").write_text(lean_cover())
    return {"slabs": len(slabs), "decisions": dict(totals), "native_stream_sha256": digest.hexdigest()}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("upstream", type=Path)
    ap.add_argument("directory", type=Path, help="saved witnesses from check_seed0_hinted_cover.py")
    ap.add_argument("output", type=Path)
    ap.add_argument("--lean", action="store_true", help="also write one named Lean kernel target per sub-slab")
    ap.add_argument("--split-after", type=int, default=1536,
                    help="compose binary children when a depth-three bin consumes at least this many words")
    opts = ap.parse_args()
    print(json.dumps(export(opts.upstream.resolve(), opts.directory, opts.output, opts.lean, opts.split_after), indent=2))
