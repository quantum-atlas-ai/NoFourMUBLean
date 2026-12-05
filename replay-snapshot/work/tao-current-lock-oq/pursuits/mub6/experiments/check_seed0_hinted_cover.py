"""Replay the hinted integer leaf tree at seed zero with its original physical labels."""

import argparse
from collections import Counter
from fractions import Fraction
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
import sys

import numpy as np

from check_atlas_tangent_norms import read_atlas
from check_seed_atlas_cap_rows import decode_dyadic
from export_first_hc1_input_check import released_record_inputs

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = "827b48379bf52fc0272654afe54f682f7eb77036"
GEOMETRY = ROOT / "notes/seed0-stagec-geometry.json.gz"
HINTS = ROOT / "notes/seed0-extra-tangent-hints.json"
CENTER_ERROR = Fraction(895, 10**19)
CHILDREN = tuple(itertools.product((-1, 1), repeat=5))


def pack(ticks):
    return sum(int(v) * 192**i for i, v in enumerate(ticks))


def unpack(code):
    return [(code // 192**i) % 192 for i in range(5)]


def split_table_proof(path):
    """Prove the same upstream tabB proposition in small kernel reductions."""
    base = path.read_text()
    starter = """private def euTerm (k : ℕ) : Bool :=
  decide (tab.eu k = cisRound (euArg k) tab.nT tab.p) &&
    decide (|euArg k| / (tab.nT+1) ≤ 1/2) &&
    decide (cisRem (euArg k) tab.nT + 1 / 2^tab.p + 1/10^20 ≤ tab.epsU)

private theorem joinNat (f : ℕ → Bool) (n m : ℕ) (first : allNat n f = true)
    (rest : allNat m (fun i => f (n+i)) = true) : allNat (n+m) f = true := by
  induction m with
  | zero => exact first
  | succ m ih =>
    obtain ⟨last,earlier⟩ := Bool.and_eq_true_iff.mp rest
    exact Bool.and_eq_true_iff.mpr ⟨last,ih earlier⟩

"""
    parts = [
        f"private theorem euGroup{i} : allNat 4 (fun j => euTerm ({i}+j)) = true := by decide +kernel"
        for i in range(0, 192, 4)
    ]
    parts.extend(["private theorem eu_ok : euB tab = true := by", "  have h0 : allNat 0 euTerm = true := rfl"])
    for i in range(0, 192, 4):
        parts.append(f"  have h{i+4} := joinNat euTerm {i} 4 h{i} euGroup{i}")
    parts.extend(["  exact h192", "private theorem ep_ok : epB tab = true := by decide +kernel"])
    for i in range(1, 6):
        parts.append(f"private theorem tree{i} : allL L{i} (treeB tab cfg.boff m{i} 3) = true := by decide +kernel")
    parts.extend([
        "theorem tabOK : tabB tab cfg pq L1 L2 L3 L4 L5 = true := by",
        "  simp only [tabB,eu_ok,ep_ok,tree1,tree2,tree3,tree4,tree5]",
        "  decide +kernel",
    ])
    old = "theorem tabOK : tabB tab cfg pq L1 L2 L3 L4 L5 = true := by decide +kernel"
    if base.count(old) != 1:
        raise ValueError("the upstream table proposition has changed")
    path.write_text(base.replace(old, starter + "\n".join(parts)))


def physical_parameters(g, record, args, output):
    p = [decode_dyadic(t) for t in record["P"]]
    u = [decode_dyadic(t) for t in record["U"]]
    if len(p) != 36 or len(u) != 144:
        raise ValueError("unexpected seed center or frame shape")
    denominator = max(x.denominator for x in u)
    if any(denominator % x.denominator for x in u):
        raise ValueError("frame entries do not share the dyadic denominator")
    frame = [[[int(u[4 * (6*j + i) + k] * denominator) for i in range(6)]
              for j in range(6)] for k in range(4)]
    bounds = {key: decode_dyadic(args[field]) + (0 if key == "rH" else CENTER_ERROR)
              for key, field in (("rH", "rH"), ("n", "nN"), ("rcol", "rcol"), ("rF", "rF"))}
    source_args = dict(Prad=[p[i:i+6] for i in range(0, 36, 6)], That=frame,
                       rads={k: 2 * g.KB.PI_HI * r for k, r in bounds.items()})
    # The released frame requires two more binary digits than the generator's default.
    old = g.DT
    try:
        g.DT = denominator
        cd = g.checker_data(source_args)
        if output:
            output.mkdir(parents=True, exist_ok=True)
            namespace = "NoFourMUBs.KernelAtlas.Seed0Check"
            title = "seed zero at the exact released radian center and dyadic frame"
            g.write_data(output, namespace, title, cd, source_args["Prad"])
            split_table_proof(output / "Data.lean")
            g.write_t2data(output, namespace, title, cd)
            # The upstream comment describes the generator default, independently of its numeric DT field.
            tangent_data = output / "T2Data.lean"
            tangent_data.write_text(tangent_data.read_text().replace("DT = 2^60", f"DT = {denominator}"))
            error = g.write_norm(output, namespace, title, source_args["Prad"], frame)
        else:
            table, table_error = g.KN.tabN_data(source_args["Prad"])
            exact_frame = [[[Fraction(x, denominator) for x in row] for row in matrix] for matrix in frame]
            error, _ = g.KN.e0_j1(table, table_error, exact_frame)
        if error != Fraction(73, 2**40) or 1 + error/4 > cd["par"].Kbar**2:
            raise ValueError("center residual exceeds the verified operator-norm budget")
    finally:
        g.DT = old
    par, tp, tc = cd["par"], cd["tp"], cd["tc"]
    if (tc.DT != denominator or par.rbar < bounds["rcol"] or par.rFbar < bounds["rF"]
            or tp.rHbar < bounds["rH"] or tp.nbar < bounds["n"]):
        raise ValueError("checker bars do not contain the published perturbations")
    return cd


def max_score(radius, denominator):
    """Largest centered wrapped score with sqrt(score) + sqrt(29) ≤ sqrt(6) D r."""
    bound = 6 * denominator**2 * radius**2
    lo, hi = -1, int(bound) + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        gap = bound - mid - 29
        if gap >= 0 and 116 * mid <= gap**2:
            lo = mid
        else:
            hi = mid
    return lo


class Labels:
    def __init__(self, data):
        self.centers = np.asarray([unpack(w) for w, n, d, m in data], dtype=np.int64)
        self.caps = [np.asarray([max_score(Fraction(n, d), 192 * 2**depth)
                                 for w, n, d, m in data], dtype=np.int64) for depth in range(4)]

    def owner(self, ticks, depth):
        scale = 2**depth
        period = 192 * scale
        delta = (ticks - self.centers * scale + period//2) % period - period//2
        # At depth ≤ 3 the sum of five squares and its square-of-sum fit in int64.
        score = 6 * (delta * delta).sum(axis=1) - delta.sum(axis=1)**2
        hits = np.flatnonzero(score <= self.caps[depth])
        return int(hits[0]) if len(hits) else None

    def cover(self, ticks, depth=0):
        label = self.owner(ticks, depth)
        if label is not None:
            return label
        if depth == 3:
            raise ValueError(f"terminal box has no physical label at depth {depth}: {ticks.tolist()}")
        return [self.cover(2*ticks + shift, depth + 1) for shift in CHILDREN]


    def check_tree(self, ticks, tree, depth=0):
        if type(tree) is int and 0 <= tree < len(self.centers):
            denom = 192 * 2**depth
            delta = [(int(k) - int(w)*2**depth + denom//2) % denom - denom//2
                     for k, w in zip(ticks, self.centers[tree])]
            score = 6 * sum(x*x for x in delta) - sum(delta)**2
            if score <= int(self.caps[depth][tree]):
                return
        elif depth < 3 and isinstance(tree, list) and len(tree) == 32:
            for shift, subtree in zip(CHILDREN, tree):
                self.check_tree(2*ticks + shift, subtree, depth+1)
            return
        raise ValueError(f"invalid refined label at {ticks.tolist()}, depth {depth}")


def replay(upstream, slab=None, output=None, verify=None):
    if subprocess.check_output(["git", "-C", upstream, "rev-parse", "HEAD"], text=True).strip() != UPSTREAM:
        raise ValueError("unexpected NoFourMUBS version")
    subprocess.run(["git", "-C", upstream, "diff", "--quiet", "HEAD", "--",
                    "kernel_atlas/generators", "proof/atlas"], check=True)
    sys.path.insert(0, str(upstream / "kernel_atlas/generators"))
    import seed_stagec as g
    import ktangent2l as tangent

    if hashlib.sha256(GEOMETRY.read_bytes()).hexdigest() != "32c299471d913e8acee3c56cea4bfc4c093443a1de3d83e53cba3c9abf7d2072":
        raise ValueError("unexpected seed-zero geometry")
    with gzip.open(GEOMETRY, "rt") as source:
        geometry = json.load(source)
    record = read_atlas()[0]
    _, args = released_record_inputs()
    cd = physical_parameters(g, record, args, output)
    labels = Labels(geometry["labels"])
    hints = dict(json.loads(HINTS.read_text()))
    stats, terminal, used_hints = {}, Counter(), set()
    owners = {k: i for k, i in geometry["terminal_bins"]}
    if len(owners) != 21277 or len(geometry["labels"]) != 741:
        raise ValueError("unexpected source catalogue")
    digest = hashlib.sha256()
    for a, b in ([slab] if slab else itertools.product(range(12), repeat=2)):
        leaves = {}
        stream = None
        recorded = None
        if verify:
            stream, pairs = json.loads((verify / f"slab-{a:02}-{b:02}.json").read_bytes())
            recorded = dict(pairs)
            if len(recorded) != len(pairs):
                raise ValueError("duplicate terminal address")
        before = sum(stats.get(("tangent", d), 0) for d in range(4))

        def finish(_acc, nodes):
            ticks = np.array([t[0] for t in nodes], dtype=np.int64)
            code = pack(ticks)
            proposed = recorded[code] if recorded is not None else None
            if code in hints:
                h = hints[code]
                if recorded is not None and proposed != {"tangent": h}:
                    raise ValueError("saved terminal tangent direction differs from the proposal")
                values = g.KT2.bin_data(cd["par"], cd["tc"], [cd["W0"]] + [node[1] for node in nodes])
                if not tangent.tang2(cd["par"], cd["t2"], 0, h, values):
                    raise ValueError(f"invalid extra tangent witness for {code}")
                leaves[code] = {"tangent": h}
                terminal["extra_tangent"] += 1
                used_hints.add(code)
            else:
                tree = labels.cover(ticks) if recorded is None else proposed
                labels.check_tree(ticks, tree)
                leaves[code] = tree
                if isinstance(tree, int):
                    terminal["source_bin" if code in owners else "other_labelled_bin"] += 1
                else:
                    terminal["subdivided"] += 1
            return True

        ok, _, streams = tangent.run(cd["par"], cd["tc"], cd["t2"], cd["W0"], cd["R5"],
                                     leaf_cb=finish, stats=stats, only=(a, b),
                                     hints=None if stream is None else {(a, b): stream})
        if not ok:
            raise ValueError(f"unsolved sub-slab {(a, b)}")
        if stream is None:
            stream = streams[a, b]
        after = sum(stats.get(("tangent", d), 0) for d in range(4))
        if len(stream) != after - before or (recorded is not None and recorded.keys() != leaves.keys()):
            raise ValueError("saved witnesses do not match the visited tree")
        witness = json.dumps([stream, sorted(leaves.items())], separators=(",", ":")).encode()
        digest.update(len(witness).to_bytes(8, "big"))
        digest.update(witness)
        if output:
            (output / f"slab-{a:02}-{b:02}.json").write_bytes(witness)
    if slab is None and used_hints != set(hints):
        raise ValueError("some supplied tangent witnesses were not visited")
    return {"tested_by_level": [stats.get(("tested", d), 0) for d in range(3, -1, -1)],
            "terminal": dict(terminal), "witness_sha256": digest.hexdigest()}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("upstream", type=Path, help="checkout of the pinned NoFourMUBS release")
    ap.add_argument("--slab", type=int, nargs=2, choices=range(12), metavar=("A", "B"))
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--output", type=Path, help="write checker inputs, tangent hints and terminal label trees")
    mode.add_argument("--verify", type=Path, help="consume the saved witnesses without searching for directions or owners")
    opts = ap.parse_args()
    print(json.dumps(replay(opts.upstream.resolve(), opts.slab, opts.output, opts.verify), indent=2))
