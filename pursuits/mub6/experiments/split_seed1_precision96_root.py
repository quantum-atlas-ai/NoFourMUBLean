"""Split an existing Precision96 third-root proof without changing its hints."""
import argparse
import hashlib
import json
from pathlib import Path

from replay_seed1_tangent_precision import source_parameters, scaled_traversal


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("slab", type=Path)
    p.add_argument("original", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("third", type=int)
    args = p.parse_args()
    row = json.loads(args.slab.read_text())
    a, b = row["window"]
    k = args.third
    assert row["tangent_bits"] == 96
    out = args.output
    checker, data, labels = source_parameters(args.source.resolve(), out / "mirror", 96)
    assert sha(out / "mirror/T2Data.lean") == row["tangent_data_sha256"]
    run = scaled_traversal(checker, 96, labels)
    roots = data["R5"]
    pieces = []
    for fourth in roots[3]:
        local = [roots[0], roots[1], [roots[2][k]], [fourth], roots[4]]
        ok, _, hints = run(*(data[x] for x in ("par", "tc", "t2", "W0")),
                           local, only=(a, b), labels=labels)
        assert ok
        pieces.append(hints[a, b])
    assert sum(pieces, []) == row["third_roots"][k]["hints"]
    tag = f"Window{a:02}{b:02}"
    part = f"Part{k:02}"
    prefix = "MUB6Joint.SecondArithmetic.Precision96." + tag
    ns = "NoFourMUBs.KernelAtlas.Seed1Precision96." + tag
    dest = out / Path(*prefix.split("."))
    dest.mkdir(parents=True, exist_ok=True)
    head = (f"\nset_option autoImplicit false\nset_option maxRecDepth 100000\n"
            f"set_option maxHeartbeats 0\nnoncomputable section\n\nnamespace {ns}\n"
            "open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed1Check\n\n")
    end = f"\nend {ns}\n"
    stem = part + "Split"
    names = [stem + "Data"]
    decls = []
    for i, h in enumerate(pieces):
        body = ",\n  ".join(", ".join(map(str, h[j:j+8])) for j in range(0, len(h), 8))
        decls.append(f"def piece{i:02} : List Nat := [\n  {body}\n]\n")
    n = len(pieces)
    decls.append(f"def splitSuffix{n:02} : List Nat := suffix{k+1:02}\n")
    for i in reversed(range(n)):
        decls.append(f"def splitSuffix{i:02} : List Nat := piece{i:02} ++ splitSuffix{i+1:02}\n")
    decls.append(f"theorem split_original : splitSuffix00 = suffix{k:02} := by rfl\n")
    decls.append(f"def runFour (c4 : CT) : List Nat → Option (List Nat) :=\n"
                 f"  top5L cfg t2cfg leaf ((((cfg.W0.add T1_{a}.v).add T2_{b}.v).add T3_{k}.v).add c4.v) T1_{a} T2_{b} T3_{k} c4 L5\n")
    (dest / (names[0]+".lean")).write_text(f"import {prefix}.Data\n"+head+"\n".join(decls)+end)
    for i in range(n):
        name = stem+f"{i:02}"
        names.append(name)
        (dest / (name+".lean")).write_text(f"import {prefix}.{names[0]}\n"+head+
            f"theorem splitBlock{i:02} : runFour T4_{i} splitSuffix{i:02} = some splitSuffix{i+1:02} := by\n"
            f"  first\n  | exact (show ∀ tail : List Nat, runFour T4_{i} (piece{i:02} ++ tail) = some tail from by\n"
            f"      intro tail\n      rfl) splitSuffix{i+1:02}\n  | decide +kernel\n"+end)
    proof = "by rfl"
    for i in reversed(range(n)):
        proof = f"splitPrepend splitBlock{i:02} ({proof})"
    (dest / (part+".lean")).write_text("".join(f"import {prefix}.{x}\n" for x in names[1:])+head+
        "private theorem splitPrepend {f : CT → List Nat → Option (List Nat)} {v : CT} {vs : List CT}\n"
        "    {start next final : List Nat} (first : f v start = some next)\n"
        "    (rest : allH vs f next = some final) : allH (v :: vs) f start = some final := by\n"
        "  change (f v start).bind (allH vs f) = some final\n  rw [first]\n  exact rest\n\n"
        f"theorem block{k:02} : runRoot T3_{k} suffix{k:02} = some suffix{k+1:02} := by\n"
        f"  rw [← split_original]\n  change allH L4 runFour splitSuffix00 = some suffix{k+1:02}\n"
        f"  exact {proof}\n"+end)
    names.append(part)
    manifest = dict(window=tag, part=part, original_data_sha256=sha(args.original/"Data.lean"),
                    original_part_sha256=sha(args.original/(part+".lean")), slab_sha256=sha(args.slab),
                    hint_counts=list(map(len,pieces)), source_sha256={n:sha(dest/(n+".lean")) for n in names},
                    build_order=names)
    (out/(tag+"-"+part+".json")).write_text(json.dumps(manifest,indent=2)+"\n")
    print(manifest["hint_counts"], flush=True)


if __name__ == "__main__":
    main()
