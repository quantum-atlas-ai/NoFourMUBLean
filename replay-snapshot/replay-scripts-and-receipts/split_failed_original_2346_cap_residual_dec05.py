"""Split only the six original affine-residual subtrees which exceeded kernel memory."""
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import re

from continue_proofs_dec03 import build, t

project = t/"group00-geometry-qa"
prefix = "MUB6Joint.PilotBox.Cap2346AffineResidual"
target = project/Path(*prefix.split("."))
data = json.loads((t/"group00-cap001-2346-original-affine-residual-pinned.json").read_bytes())
raw = (t/"group00-cap001-2346-original-affine-residual-pinned-tree.bin").read_bytes()
assert len(raw)==data["length"] and sha256(raw).hexdigest()==data["tree_sha256"]
shards = (18,44,62,79,88,143)
scratch = t/"six-original-cap-affine-residual-subtrees-dec05"


@cache
def end_of(node):
    return node+1 if raw[node]<3 else end_of(end_of(node+1))


def literal(node):
    if raw[node]<3:
        return f".leaf {raw[node]}"
    return f".branch {raw[node]-3} ({literal(node+1)}) ({literal(end_of(node+1))})"


def vec(box):
    return "!["+", ".join(f"⟨{a}, {b}⟩" for a,b in box)+"]"


def children(box, j):
    a,b=box[j]
    midpoint=(a+b)//2
    return box[:j]+((a,midpoint),)+box[j+1:], box[:j]+((midpoint,b),)+box[j+1:]


def put(path, data):
    path.parent.mkdir(parents=True,exist_ok=True)
    if not path.is_file() or path.read_bytes()!=data:
        path.write_bytes(data)


header = f"""
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace {prefix}
open CapBoxRange CapBoxTree CapBoxQuadratic
"""


def stage():
    failed=(t/"group00-2346-cap-published-affine-residual-bounded.log").read_text()
    for index in shards:
        # We replace only the six verified memory failures and keep the original source on disk.
        current = target/f"Chunk{index:03}.lean"
        initial = scratch/current.name
        if not initial.is_file():
            put(initial,current.read_bytes())
        original = initial.read_text()
        title = f"{index:03}"
        assert f"Chunk{title}.lean:20:2" in failed
        offset = int(re.search(r"at subdivision node (\d+)\.",original)[1])
        bounds = original.split(f"def box{title} : Box := ",1)[1].split("\n",1)[0]
        box = tuple(tuple(map(int,x)) for x in re.findall(r"⟨(-?\d+), (-?\d+)⟩",bounds))
        assert len(box)==4
        old_tree = original.split(f"def tree{title} : Tree :=\n  ",1)[1].split("\n",1)[0]
        assert old_tree == literal(offset)
        imports = []
        filled = {}
        joins = []
        subdir = "Split" + title

        def recurse(at, b):
            tree, proof = f"treeAffine{at}", f"checkAffine{at}"
            if end_of(at)-at <= 180:
                module = f"{subdir}.Node{at}"
                body = f"""import {prefix}.Data

{header}
/-- This is the exact original subtree at byte offset {at}. -/
def {tree} : Tree := {literal(at)}

/-- Check the original box and all leaf tests in this subtree. -/
theorem {proof} : check capTest ({vec(b)} : Box) {tree} = true := by
  decide +kernel

end {prefix}
"""
                src = target/subdir/f"Node{at}.lean"
                put(src,body.encode())
                imports.append(f"import {prefix}.{module}")
                filled[at] = {"tree_bytes":end_of(at)-at,"box":b,"sha256":sha256(body.encode()).hexdigest()}
                return tree, proof
            coord = raw[at]-3
            assert 0<=coord<4
            l,r = children(b,coord)
            left,lproof = recurse(at+1,l)
            right,rproof = recurse(end_of(at+1),r)
            joins.append(f"""private def {tree} : Tree := .branch {coord} {left} {right}

private theorem {proof} : check capTest ({vec(b)} : Box) {tree} = true := by
  exact join_affine{title} _ {coord} {left} {right} {lproof} {rproof}
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
""")
            return tree, proof

        total, verified = recurse(offset,box)
        glue = f"""
private theorem join_affine{title} (b : Box) (j : Fin 4) (l r : Tree) {{bl br : Box}}
    (cl : check capTest bl l = true) (cr : check capTest br r = true)
    (hl : left b j (midpoint b j) = bl) (hr : right b j (midpoint b j) = br) :
    check capTest b (.branch j l r) = true := by
  change (check capTest (left b j (midpoint b j)) l &&
    check capTest (right b j (midpoint b j)) r) = true
  rw [hl, hr]
  exact Bool.and_eq_true_iff.mpr ⟨cl,cr⟩
"""
        payload = "\n".join(imports+["import Mathlib.Tactic.FinCases","import Lean.Util.CollectAxioms"]) + header + glue
        payload += "\n" + "\n".join(joins)+f"""
/-- The closed input box of the original subtree at byte offset {offset}. -/
def box{title} : Box := {bounds}

/-- The same original branch instructions, assembled from the verified children. -/
def tree{title} : Tree := {total}

/-- The rebuilt finite proof uses all the original leaf tests in their original positions. -/
theorem check{title} : check capTest box{title} tree{title} = true := {verified}

#print axioms check{title}
run_cmd do
  for ax in ← Lean.collectAxioms ``check{title} do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

end {prefix}
"""
        put(current,payload.encode())
        report = {"original_sha256":sha256(original.encode()).hexdigest(),
                  "original_tree_sha256":data["tree_sha256"],"offset":offset,
                  "leaves":filled,"rebuilt_sha256":sha256(payload.encode()).hexdigest()}
        put(scratch/f"chunk{title}-split-inputs.json",(json.dumps(report,indent=2)+"\n").encode())


if __name__ == "__main__":
    stage()
    build("group00-2346-original-cap-residual-six-chunks-split",project,
          [prefix+f".Chunk{i:03}" for i in shards],6)
    build("group00-2346-cap-published-affine-residual-bounded",project,[prefix+".RealBound"],8)
    build("group00-2346-on-original-cap-affine-predictor-residual",project,[prefix+".PredictorResidual"],8)
