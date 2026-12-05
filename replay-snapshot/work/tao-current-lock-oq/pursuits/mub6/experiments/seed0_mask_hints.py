"""Export the independent masks, neighborhood covers and raw cross symmetry of the seed-0 graph."""

import argparse
from pathlib import Path

from check_seed0_first_order_pair import inputs
from seed0_support_graph import build_graph, data, joined, peel


NS = "QatlibOpenQuestions.MUB6.Seed0Support"
ROOT = "QatlibOpenQuestions.OpenQuestions.MUB6"


def preamble(imports, title, namespace):
    return ["module", "", *["public import "+i for i in imports], "import Lean.Util.CollectAxioms",
            "", "/-! "+title, "oq_supports: mub6", "-/", "", "@[expose] public section",
            "set_option autoImplicit false", "set_option warningAsError true",
            "set_option maxRecDepth 10000", f"namespace {NS}.{namespace}",
            "open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover", ""]


def pack_indices(mask):
    packed = 0
    while mask:
        bit = mask & -mask
        packed = (packed << 10) | bit.bit_length()
        mask -= bit
    return packed


def lookup_module(orth, *, cross=False):
    name = "FastCross" if cross else "FastOrth"
    source = "rawU" if cross else "rawO"
    imports = [ROOT+(".Seed0SymmetryHints" if cross else ".Seed0SupportHints")]
    description = ("Balanced lookup of the original cross rows. All 741 values are verified."
                   if cross else "Balanced lookup of the published possible-orthogonality rows. The kernel compares all 741 values.")
    lines = preamble(imports,description,name)
    width = 8
    blocks = [orth[i:i+width] for i in range(0,len(orth),width)]
    for i,rows in enumerate(blocks):
        lines += [f"def block{i} : Array Nat := #["+", ".join(hex(x) for x in rows)+"]"]

    def select(lo,hi,indent):
        if hi == lo+1:
            return [indent+f"block{lo}"]
        mid = (lo+hi)//2
        return ([indent+f"if n < {width*mid} then"] + select(lo,mid,indent+"  ") +
                [indent+"else"] + select(mid,hi,indent+"  "))

    lines += ["", "def get (n : Nat) : Nat :=", "  let block :="] + select(0,len(blocks),"    ")
    lines += [f"  block.getD (n%{width}) 0", "", f"theorem correct : Represents get {source} := by decide +kernel",
              "#print axioms correct", f"end {NS}.{name}", ""]
    return "\n".join(lines)


def mask_module(masks, first, stop, *, cross=False):
    name = ("Cross" if cross else "Masks")+f"{first}To{stop}"
    table = "FastCross" if cross else "FastOrth"
    check = "checkSym" if cross else "checkMask"
    hint = "hintSymmetry" if cross else "hintMask"
    sound = "symmetry_of_hint" if cross else "mask_of_hint"
    imports = [ROOT+(".Seed0CrossLookup" if cross else ".Seed0OrthLookup")]
    lines = preamble(imports, "The whole original mask is compared before testing the listed set bits.",name)
    chunks = [masks[i:min(i+8,stop)] for i in range(first,stop,8)]
    lines += ["noncomputable def hints : Array (Array (Nat × Nat)) := #["]
    for i,group in enumerate(chunks):
        entries = ", ".join(f"({hex(m)},{hex(pack_indices(m))})" for m in group)
        lines.append("  #["+entries+"]"+("," if i+1<len(chunks) else ""))
    lines += ["]", "", "noncomputable def test (i : Nat) : Bool :=", f"  let j := i - {first}",
              "  let x := (hints.getD (j/8) #[]).getD (j%8) (0,0)",
              f"  {hint} {table}.get i x.1 x.2", ""]
    pieces = []
    for i in range(first,stop,8):
        n = min(8,stop-i)
        lines += [f"private theorem part{i} : checkRange {i} test {n} = true := by decide +kernel"]
        pieces.append((i,n,f"part{i}"))
    _,n,term = joined(pieces,"test")
    lines += [f"private theorem tested : checkRange {first} test {n} = true :=", "  "+term, "",
              f"theorem verified : checkRange {first} {check} {n} = true :=",
              f"  range_implies (p := test) (fun i => {sound} {table}.correct i _ _) {first} {n} tested",
              "#print axioms verified", f"end {NS}.{name}", ""]
    return "\n".join(lines)


def aggregate(parts):
    imports = [ROOT+".Seed0ColoringShape"]
    imports += [ROOT+f".Seed0IndependentMasks.Masks{start}To{stop}" for start,stop in parts]
    lines = preamble(imports,"All four removal domains and all independent masks of the physical graph.","PhysicalColoring")
    pieces = [(i,j-i,f"Masks{i}To{j}.verified") for i,j in parts]
    _,n,term = joined(pieces,"checkMask")
    lines += [f"theorem masks : checkRange 0 checkMask {n} = true :=", "  "+term,"",
              "theorem actual : Coloring := ⟨masks,covers,domains⟩", "#print axioms actual",
              "run_cmd do", "  for a in ← Lean.collectAxioms ``actual do",
              '    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom: {a}"',
              f"end {NS}.PhysicalColoring",""]
    return "\n".join(lines)


def neighborhood_module(start,stop):
    name = f"Covers{start}To{stop}"
    lines = preamble([ROOT+".Seed0SupportGraphLogic"],"Neighborhood masks for a consecutive interval of real labels.",name)
    pieces = []
    for i in range(start,stop,8):
        n = min(8,stop-i)
        lines.append(f"private theorem part{i} : checkRange {i} checkCover {n} = true := by decide +kernel")
        pieces.append((i,n,f"part{i}"))
    _,n,term = joined(pieces,"checkCover")
    lines += [f"theorem verified : checkRange {start} checkCover {n} = true :=", "  "+term,
              "#print axioms verified", f"end {NS}.{name}",""]
    return "\n".join(lines)


def shape_module(parts):
    imports = [ROOT+f".Seed0IndependentMasks.Covers{i}To{j}" for i,j in parts]
    lines = preamble(imports,"All four removal domains and all five-color neighborhood covers.","PhysicalColoring")
    pieces = [(i,j-i,f"Covers{i}To{j}.verified") for i,j in parts]
    _,n,term = joined(pieces,"checkCover")
    lines += [f"theorem covers : checkRange 0 checkCover {n} = true :=", "  "+term, "",
              "theorem domains : ∀ k : Fin 4, ∀ v : Fin 741, (domain k).testBit v.val = decide (k ≤ rank v) := by",
              "  decide +kernel", "", "#print axioms covers", "#print axioms domains",
              f"end {NS}.PhysicalColoring",""]
    return "\n".join(lines)


def main(output):
    seed, phases = inputs()
    orth,cross = build_graph(seed,phases)
    levels,ranks,masks,choices = peel(orth,cross)
    fixed = Path(__file__).resolve().parents[3]/"QatlibOpenQuestions/OpenQuestions/MUB6/Seed0SupportGraphData.lean"
    if data(orth,cross,levels,ranks,masks,choices) != fixed.read_text():
        raise ValueError("the re-created graph does not match the checked-in source")
    dest = output/"Seed0IndependentMasks"
    dest.mkdir(parents=True,exist_ok=True)
    (output/"Seed0OrthLookup.lean").write_text(lookup_module(orth))
    parts = [(a,min(a+64,len(masks))) for a in range(0,len(masks),64)]
    for a,b in parts:
        (dest/f"Masks{a}To{b}.lean").write_text(mask_module(masks,a,b))
    (output/"Seed0PhysicalColoring.lean").write_text(aggregate(parts))
    cover_parts = [(i,min(i+80,len(orth))) for i in range(0,len(orth),80)]
    for i,j in cover_parts:
        (dest/f"Covers{i}To{j}.lean").write_text(neighborhood_module(i,j))
    (output/"Seed0ColoringShape.lean").write_text(shape_module(cover_parts))
    symdir = output/"Seed0SymmetryRows"
    symdir.mkdir(exist_ok=True)
    (output/"Seed0CrossLookup.lean").write_text(lookup_module(cross,cross=True))
    for i in range(0,len(cross),32):
        j = min(i+32,len(cross))
        (symdir/f"Cross{i}To{j}.lean").write_text(mask_module(cross,i,j,cross=True))
    print(f"Generated {len(parts)} mask intervals, {len(cover_parts)} neighborhood intervals, and {(len(cross)+31)//32} symmetry intervals.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    main(p.parse_args().output)
