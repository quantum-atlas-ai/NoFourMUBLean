"""Join each genuine retained M=96 code to its physical cluster by a checked lookup."""

import argparse
import json
from pathlib import Path

from terminal_geometry import midpoint, render, source_clusters


def addresses(bins, clusters):
    entries = [None] * len(bins)
    indices = {midpoint(b): i for i, b in enumerate(bins)}
    if len(clusters) != 155 or len(indices) != 6270:
        raise ValueError("unexpected numbers of source cells or clusters")
    for expected, (_, points) in enumerate(clusters):
        for pos, code in enumerate(points):
            i = indices[code]
            if entries[i] is not None:
                raise ValueError("duplicate terminal cell")
            entries[i] = 256 * pos + expected
    if None in entries:
        raise ValueError("unassigned terminal cell")
    return entries


def range_proof(parts):
    if len(parts) == 1:
        return parts[0]
    middle = len(parts)//2
    a, n, l = range_proof(parts[:middle])
    b, m, r = range_proof(parts[middle:])
    assert a + n == b
    return a, n + m, f"(checked_append {a} test {n} {m} {l} {r})"


def lookup_module(entries):
    prefix = "QatlibOpenQuestions.OpenQuestions.MUB6."
    lines = ["module", "", f"public import {prefix}TaoTerminalPublished",
             f"public import {prefix}TaoTerminalAddress", f"public import {prefix}TaoRefinedTables",
             "", "/-! The 6,270 original M=96 codes match all five digits of their published bin.",
             "oq_supports: mub6", "-/", "", "@[expose] public section",
             "set_option autoImplicit false", "set_option warningAsError true", "set_option maxRecDepth 10000",
             "namespace QatlibOpenQuestions.MUB6.TaoTerminal.Published",
             "open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover", "",
             "noncomputable def addresses : Array (Array Nat) := #["]
    chunks = [entries[i:i+32] for i in range(0,len(entries),32)]
    lines.extend("  #["+", ".join(map(str,c))+"]"+("," if i+1<len(chunks) else "") for i,c in enumerate(chunks))
    lines += ["]", "", "noncomputable def address (j : Nat) := (addresses.getD (j/32) #[]).getD (j%32) 0",
              "noncomputable def test (j : Nat) := agrees groups (address j) (TaoRefined.level96.keptCode j)", ""]
    parts = []
    for start in range(0,len(entries),64):
        count = min(64,len(entries)-start)
        name = f"range{start}"
        lines.append(f"private theorem {name} : checkRange {start} test {count} = true := by decide +kernel")
        parts.append((start,count,name))
    _, n, proof = range_proof(parts)
    lines += [f"theorem checked : checkRange 0 test {n} = true :=", "  "+proof,"",
              "theorem source_member (j : Fin 6270) :",
              "    ∃ c ∈ groups.flatten, ∃ b ∈ c.bins, ∀ i : Fin 5, StageCTerminal.digit b i.succ =",
              "      ((2 * TaoRefined.component 96 (TaoRefined.level96.keptCode j.val) i + 1 : Nat) : Int) :=",
              "  agrees_sound (a := address j.val) (checked_at 0 test checked j.val (Nat.zero_le _) j.isLt)",
              "#print axioms source_member", "", "end QatlibOpenQuestions.MUB6.TaoTerminal.Published", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("bins",type=Path)
    p.add_argument("output_dir",type=Path)
    a = p.parse_args()
    clusters = source_clusters(a.bins)
    published = render(clusters, physical=True)
    published = published.replace("@[expose] public section","/-! Original 155 Tao clusters, terminal bins and their continuous membership.\noq_supports: mub6\n-/\n\n@[expose] public section",1)
    (a.output_dir/"TaoTerminalPublished.lean").write_text(published)
    (a.output_dir/"TaoTerminalSourceLookup.lean").write_text(lookup_module(addresses(json.loads(a.bins.read_bytes()),clusters)))
