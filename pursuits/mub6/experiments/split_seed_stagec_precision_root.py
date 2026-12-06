"""Split oversize released-seed Stage C third roots at the fourth-root boundary.

Exact ordered hint concatenation is checked before generating proof candidates.
"""
import argparse
import hashlib
import json
from pathlib import Path

from replay_seed_stagec_precision import source_parameters, scaled_traversal


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def split(row, slab, original, out, k, run, data, labels, fifth_threshold):
    a, b = row["window"]
    index, bits = row["seed"], row["tangent_bits"]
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
    prefix = f"MUB6Joint.SeedReplay.Seed{index:04}.Precision{bits}." + tag
    ns = f"NoFourMUBs.KernelAtlas.Seed{index}Precision{bits}." + tag
    dest = out / Path(*prefix.split("."))
    dest.mkdir(parents=True, exist_ok=True)
    head = (f"\nset_option autoImplicit false\nset_option maxRecDepth 100000\n"
            f"set_option maxHeartbeats 0\nnoncomputable section\n\nnamespace {ns}\n"
            f"open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed{index}Check\n\n")
    end_text = f"\nend {ns}\n"
    stem = part + "Split"
    names = [stem + "Data"]
    decls = []
    for i, h in enumerate(pieces):
        body = ",\n  ".join(", ".join(map(str, h[j:j+8])) for j in range(0, len(h), 8))
        decls.append(f"def {part}Piece{i:02} : List Nat := [\n  {body}\n]\n")
    n = len(pieces)
    decls.append(f"def {part}Suffix{n:02} : List Nat := suffix{k+1:02}\n")
    for i in reversed(range(n)):
        decls.append(f"def {part}Suffix{i:02} : List Nat := {part}Piece{i:02} ++ {part}Suffix{i+1:02}\n")
    decls.append(f"theorem {part}Original : {part}Suffix00 = suffix{k:02} := by rfl\n")
    decls.append(f"def {part}RunFour (c4 : CT) : List Nat → Option (List Nat) :=\n"
                 f"  top5L cfg t2cfg leaf ((((cfg.W0.add T1_{a}.v).add T2_{b}.v).add T3_{k}.v).add c4.v) T1_{a} T2_{b} T3_{k} c4 L5\n")
    (dest / (names[0]+".lean")).write_text(f"import {prefix}.Data\n"+head+"\n".join(decls)+end_text)
    fifth_hint_counts = {}
    for i in range(n):
        name = stem+f"{i:02}"
        if len(pieces[i]) > fifth_threshold:
            fifth = []
            for root in roots[4]:
                local = [roots[0], roots[1], [roots[2][k]], [roots[3][i]], [root]]
                ok, _, hints = run(*(data[x] for x in ("par", "tc", "t2", "W0")),
                                   local, only=(a, b), labels=labels)
                assert ok
                fifth.append(hints[a, b])
            assert sum(fifth, []) == pieces[i]
            sub = f"{part}Fourth{i:02}"
            fm = name + "FifthData"
            names.append(fm)
            fdecls = []
            for j, h in enumerate(fifth):
                body = ",\n  ".join(", ".join(map(str,h[z:z+8])) for z in range(0,len(h),8))
                fdecls.append(f"def {sub}Piece{j:02} : List Nat := [\n  {body}\n]\n")
            nf = len(fifth)
            fdecls.append(f"def {sub}Suffix{nf:02} : List Nat := {part}Suffix{i+1:02}\n")
            for j in reversed(range(nf)):
                fdecls.append(f"def {sub}Suffix{j:02} : List Nat := {sub}Piece{j:02} ++ {sub}Suffix{j+1:02}\n")
            fdecls.append(f"theorem {sub}Original : {sub}Suffix00 = {part}Suffix{i:02} := by rfl\n")
            fdecls.append(f"def {sub}RunFive (c5 : CT) : List Nat → Option (List Nat) :=\n"
                f"  binL cfg t2cfg leaf 3 (((((cfg.W0.add T1_{a}.v).add T2_{b}.v).add T3_{k}.v).add T4_{i}.v).add c5.v) T1_{a} T2_{b} T3_{k} T4_{i} c5\n")
            (dest / (fm+".lean")).write_text(f"import {prefix}.{names[0]}\n"+head+"\n".join(fdecls)+end_text)
            fnames=[]
            for j in range(nf):
                fn = name+f"Fifth{j:02}"
                names.append(fn); fnames.append(fn)
                (dest / (fn+".lean")).write_text(f"import {prefix}.{fm}\n"+head+
                    f"theorem {sub}Block{j:02} : {sub}RunFive T5_{j} {sub}Suffix{j:02} = some {sub}Suffix{j+1:02} := by\n"
                    f"  first\n  | exact (show ∀ tail : List Nat, {sub}RunFive T5_{j} ({sub}Piece{j:02} ++ tail) = some tail from by\n"
                    f"      intro tail\n      rfl) {sub}Suffix{j+1:02}\n  | decide +kernel\n"+end_text)
            proof5 = "by rfl"
            for j in reversed(range(nf)):
                proof5 = f"fifthPrepend {sub}Block{j:02} ({proof5})"
            names.append(name)
            (dest / (name+".lean")).write_text("".join(f"import {prefix}.{x}\n" for x in fnames)+head+
                "private theorem fifthPrepend {f : CT → List Nat → Option (List Nat)} {v : CT} {vs : List CT}\n"
                "    {start next final : List Nat} (first : f v start = some next)\n"
                "    (rest : allH vs f next = some final) : allH (v :: vs) f start = some final := by\n"
                "  change (f v start).bind (allH vs f) = some final\n  rw [first]\n  exact rest\n\n"
                f"theorem {part}Block{i:02} : {part}RunFour T4_{i} {part}Suffix{i:02} = some {part}Suffix{i+1:02} := by\n"
                f"  rw [← {sub}Original]\n  change allH L5 {sub}RunFive {sub}Suffix00 = some {part}Suffix{i+1:02}\n"
                f"  exact {proof5}\n"+end_text)
            fifth_hint_counts[str(i)] = list(map(len,fifth))
        else:
            names.append(name)
            (dest / (name+".lean")).write_text(f"import {prefix}.{names[0]}\n"+head+
                f"theorem {part}Block{i:02} : {part}RunFour T4_{i} {part}Suffix{i:02} = some {part}Suffix{i+1:02} := by\n"
                f"  first\n  | exact (show ∀ tail : List Nat, {part}RunFour T4_{i} ({part}Piece{i:02} ++ tail) = some tail from by\n"
                f"      intro tail\n      rfl) {part}Suffix{i+1:02}\n  | decide +kernel\n"+end_text)
    proof = "by rfl"
    for i in reversed(range(n)):
        proof = f"splitPrepend {part}Block{i:02} ({proof})"
    (dest / (part+".lean")).write_text("".join(f"import {prefix}.{stem}{i:02}\n" for i in range(n))+head+
        "private theorem splitPrepend {f : CT → List Nat → Option (List Nat)} {v : CT} {vs : List CT}\n"
        "    {start next final : List Nat} (first : f v start = some next)\n"
        "    (rest : allH vs f next = some final) : allH (v :: vs) f start = some final := by\n"
        "  change (f v start).bind (allH vs f) = some final\n  rw [first]\n  exact rest\n\n"
        f"theorem block{k:02} : runRoot T3_{k} suffix{k:02} = some suffix{k+1:02} := by\n"
        f"  rw [← {part}Original]\n  change allH L4 {part}RunFour {part}Suffix00 = some suffix{k+1:02}\n"
        f"  exact {proof}\n"+end_text)
    names.append(part)
    manifest = dict(window=tag, part=part, original_data_sha256=sha(original/"Data.lean"),
                    original_part_sha256=sha(original/(part+".lean")), slab_sha256=sha(slab),
                    hint_counts=list(map(len,pieces)), fifth_hint_counts=fifth_hint_counts, source_sha256={n:sha(dest/(n+".lean")) for n in names},
                    build_order=names)
    (out/(tag+"-"+part+".json")).write_text(json.dumps(manifest,indent=2)+"\n")
    print(tag, part, manifest["hint_counts"], flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("slabs", type=Path)
    p.add_argument("original", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--trace", type=Path, required=True)
    p.add_argument("--trace-sha256", required=True)
    p.add_argument("--seed", type=int, required=True)
    p.add_argument("--bits", type=int, default=96)
    p.add_argument("--threshold", type=int, default=3000)
    p.add_argument("--fifth-threshold", type=int, default=3000)
    p.add_argument("--window", type=int, nargs=2, action="append", help="optional exact window subset")
    args = p.parse_args()
    checker, data, labels = source_parameters(args.source.resolve(), args.output / "mirror",
        args.bits, args.seed, args.trace, args.trace_sha256)
    run = scaled_traversal(checker, args.bits, labels)
    for slab in sorted(args.slabs.glob("Slab*.json")):
        row = json.loads(slab.read_text())
        a,b = row["window"]
        if args.window is not None and [a,b] not in args.window:continue
        assert row["seed"] == args.seed and row["tangent_bits"] == args.bits
        assert row["trace_sha256"] == args.trace_sha256
        assert sha(args.output / "mirror/T2Data.lean") == row["tangent_data_sha256"]
        for k, root in enumerate(row["third_roots"]):
            if len(root["hints"]) > args.threshold:
                original = args.original / "MUB6Joint/SeedReplay" / f"Seed{args.seed:04}" / f"Precision{args.bits}" / f"Window{a:02}{b:02}"
                split(row, slab, original, args.output, k, run, data, labels, args.fifth_threshold)


if __name__ == "__main__":
    main()
