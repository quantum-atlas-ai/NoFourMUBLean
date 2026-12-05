"""Bind integer Gram checking to original T0 cap matrices."""
from fractions import Fraction
from hashlib import sha256
import json
from math import lcm
from pathlib import Path
import sys

from continue_proofs_dec03 import t,build

branch=t.parent/"mub6-fourier-sc175-20261204"
sys.path.insert(0,str(branch/"pursuits/mub6/experiments"))
from atlas_affine_transfers import read_atlas,read_seed,inverse,check_one,PI_RANGE,read_dyadic
from check_seed_atlas_cap_rows import ATLAS

project=t/"oq-mub6-70cd56c9"
namespace="QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer"
division=Path("QatlibOpenQuestions/OpenQuestions/MUB6")
assembly=project/division/"AtlasIntegerGramPilot.lean"
raw=read_atlas(ATLAS)
lines=["module","","public import "+".".join(division.parts)+".AtlasIntegerGram",
       "import Lean.Util.CollectAxioms","","/-! The original caps of seed 1 with integer-cleared Gram identities.",
       "oq_supports: mub6","-/","","@[expose] public section","",
       "set_option autoImplicit false","set_option warningAsError true",
       "set_option maxRecDepth 25000", "set_option maxHeartbeats 0","",
       f"namespace {namespace}.OriginalIntegerGram","open Finset",""]
locators=[]
for index,cap in enumerate(raw["seeds"][1]["caps"]["caps"]):
    source=raw["seeds"][1]
    edge=source["transfers"][cap["group_index"]]
    if edge["kind"]!="T0" or any(edge["wind"]):
        continue
    target=raw["seeds"][edge["target"]]
    k,rows,pivots,mult,lam,s=check_one(read_seed(source),read_seed(target),inverse(read_seed(target)[1]),edge["wind"],cap,Fraction(0))
    normal=[Fraction(x) for x in cap["v"]]+[-read_dyadic(cap["h"])]
    rationals=[v for matrix in (k,rows) for row in matrix for v in row]+pivots+normal+[mult,lam,s]
    den=lcm(*(r.denominator for r in rationals))
    def integer(x):
        n=x*den
        assert n.denominator==1
        return int(n)
    def vec(a):
        return "!["+", ".join(str(integer(x)) for x in a)+"]"
    def table(a):
        return "!["+",\n    ".join(vec(row) for row in a)+"]"
    def dot(a,i,j):
        return sum(integer(row[i])*integer(row[j]) for row in a)
    for i in range(5):
        for j in range(5):
            left=2*den*dot(k,i,j)+2*sum(integer(p)*integer(row[i])*integer(row[j]) for p,row in zip(pivots,rows,strict=True))
            left+=den*integer(mult)*(integer(normal[i])*(j==4)+(i==4)*integer(normal[j]))
            right=2*den**2*(integer(lam)*(i==j)+(integer(s)-2*integer(lam))*(i==4)*(j==4))
            assert left==right
    name=f"cap{index:02}"
    lines += [f"/-- The exact affine certificate for original cap {index} of seed 1. -/",
              f"def {name} : IntegerGram where",f"  den := {den}",f"  map := {table(k)}",
              f"  rows := {table(rows)}",f"  pivots := {vec(pivots)}",f"  normal := {vec(normal)}",
              f"  capWeight := {integer(mult)}",f"  sphereWeight := {integer(lam)}",f"  bound := {integer(s)}","",
              f"/-- The original cap {index} satisfies the cleared coefficient identities. -/",
              f"theorem {name}_checked : {name}.contained := by decide +kernel", "",
              f"/-- Every point of original cap {index} has normalized target norm strictly below one. -/",
              f"theorem {name}_inside (z : Fin 5 → ℝ)",
              "    (hunit : ∑ i, (z i)^2 = 2) (hone : z 4 = 1)",
              f"    (hcap : 0 ≤ ∑ i, ({name}.coeff ({name}.normal i) : ℝ) * z i) :",
              f"    (∑ r, (∑ i, ({name}.coeff ({name}.map r i) : ℝ) * z i)^2) < 1 := by",
              f"  exact transfer_of_rat _ _ _ _ _ _ _ ({name}.gram {name}_checked) z hunit hone hcap", ""]
    locators.append([index,edge["target"],den.bit_length()])
assert locators
names=", ".join(f"``cap{i:02}_inside" for i,_,_ in locators)
lines+=["run_cmd do",f"  for d in #[{names}] do","    for ax in ← Lean.collectAxioms d do",
        "      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do",
        '        throwError "{d} depends on {ax}"',"",f"end {namespace}.OriginalIntegerGram",""]
assembly.write_text("\n".join(lines))
record={"original_seed":1,"caps":[{"cap":i,"target":target,"den_bits":bits} for i,target,bits in locators],
        "lean_sha256":sha256(assembly.read_bytes()).hexdigest()}
(t/"atlas-int-gram-seed1-metadata.json").write_text(json.dumps(record,indent=2)+"\n")
print("Prepared",len(locators),"original seed 1 cap identities",flush=True)
if "--check" in sys.argv:
    build("integer-gram-on-original-same-corner-caps-of-seed1",project,
          [".".join(division.parts)+".AtlasIntegerGramPilot"],4)
