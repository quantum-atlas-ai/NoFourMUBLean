"""Generate row proofs for actual seed-0 labels, including the two continuous directions."""

import argparse
from pathlib import Path

from check_seed0_first_order_pair import inputs
from seed0_support_graph import joined, label_coordinates, pair_witness


def pack(bounds):
    if any(x < 0 or x >= 2**32 for x in bounds):
        raise ValueError("a bound does not fit its source field")
    return sum(x << (32*i) for i,x in enumerate(bounds))


def module(seed, phases, first, stop):
    n = len(seed["labels"])
    if n != 741 or not 0 <= first < stop <= n:
        raise ValueError("invalid original row interval")
    radii,digits = label_coordinates(seed)
    lines = ["module", "", "public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IntegerEdges",
             "import Lean.Util.CollectAxioms", "", "/-! Physical exclusions for consecutive actual seed-0 rows.",
             "oq_supports: mub6", "-/", "", "@[expose] public section", "set_option autoImplicit false",
             "set_option warningAsError true", "set_option maxRecDepth 10000",
             "namespace QatlibOpenQuestions.MUB6.Seed0Support",
             "open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover", ""]
    for a in range(first,stop):
        lines.extend([f"namespace Row{a}", ""])
        if a:
            words = [pack(pair_witness(a,b,radii,digits,phases)) for b in range(a)]
            chunks = [words[j:j+16] for j in range(0,a,16)]
            lines += ["noncomputable def bounds : Array (Array Nat) := #["]
            for j,chunk in enumerate(chunks):
                lines.append("  #[" + ", ".join(hex(w) for w in chunk) + "]" + ("," if j+1<len(chunks) else ""))
            lines += ["]", "", "noncomputable def entry (b : Nat) : PairEntry :=",
                      f"  fromPacked {a} (Fin.ofNat 741 b) ((bounds.getD (b/16) #[]).getD (b%16) 0)",
                      "noncomputable def test (b : Nat) := (entry b).integerCheck", ""]
            blocks = []
            for b in range(0,a,16):
                count = min(16,a-b)
                proof = f"part{b}"
                lines.append(f"private theorem {proof} : checkRange {b} test {count} = true := by decide +kernel")
                blocks.append((b,count,proof))
            _, count, proof = joined(blocks,"test")
            lines += [f"private theorem tested : checkRange 0 test {count} = true :=", "  " + proof, "",
                      f"theorem physical : PhysicalRow {a} := by", "  intro b hb",
                      "  have h := (entry b.val).both_directions (checked_at 0 test tested b.val (Nat.zero_le _) hb)",
                      f"  change labelsPhysical {a} (Fin.ofNat 741 b.val) ∧ labelsPhysical (Fin.ofNat 741 b.val) {a} at h",
                      "  have idb : Fin.ofNat 741 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)",
                      "  rwa [idb] at h"]
        else:
            lines += ["theorem physical : PhysicalRow 0 := by", "  intro b hb", "  exact (Nat.not_lt_zero _ hb).elim"]
        lines += ["#print axioms physical", f"end Row{a}", ""]
    pieces = [(i, 1, f"(singleton_row {i} Row{i}.physical)") for i in range(first,stop)]
    while len(pieces) > 1:
        next_parts = []
        for i in range(0,len(pieces),2):
            a,l,left = pieces[i]
            if i+1 == len(pieces):
                next_parts.append(pieces[i])
                continue
            b,r,right = pieces[i+1]
            if a+l != b:
                raise ValueError("row order changed")
            next_parts.append((a,l+r,f"(join_rows {a} {l} {r} {left} {right})"))
        pieces = next_parts
    block = f"rows{first}To{stop}"
    lines += [f"theorem {block} : RowRange {first} {stop-first} :=", "  "+pieces[0][2], "",
              f"#print axioms {block}"]
    lines += ["run_cmd do", "  for n in #["+", ".join(f"``Row{i}.physical" for i in range(first,stop))+"] do",
              "    for a in ← Lean.collectAxioms n do",
              "      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError \"{n} uses {a}\"",
              "", "end QatlibOpenQuestions.MUB6.Seed0Support", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("first", type=int)
    p.add_argument("stop", type=int)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    source, phase_table = inputs()
    args.output.write_text(module(source,phase_table,args.first,args.stop))
