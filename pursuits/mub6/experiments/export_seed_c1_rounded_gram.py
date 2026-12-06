"""Emit finite Gram certificate modules from an independently verified projected packet.

The modules establish operator bounds of the *rounded* matrices; actual
physical matrix bindings and derivative transport are separate obligations.
"""
import argparse
from fractions import Fraction as F
import gzip
import hashlib
import json
from pathlib import Path

PREFIX="QatlibOpenQuestions.OpenQuestions.MUB6"


def rat(x):
    q=F(x);return str(q.numerator) if q.denominator==1 else f"({q.numerator}/{q.denominator})"


def mat(rows):
    return "Matrix.of !["+",\n  ".join("!["+",".join(map(str,r))+"]" for r in rows)+"]"


def emit(seed,label,data,packet_sha,path):
    a=data["numerator"];f=data["factor"];m,n=len(a),len(a[0])
    if any(len(r)!=n or any(type(x)!=int for x in r) for r in a) or len(f)!=m or any(len(r)!=m or any(type(x)!=int for x in r) for r in f):
        raise ValueError("bad integer matrix")
    if data["scale"]!=2**20:raise ValueError("unexpected rounded grid")
    mod=f"SeedAtlasSeed{seed:04}Rounded{label}"
    ns=f"QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed{seed:04}.{label}"
    parts=["module",f"public import {PREFIX}.SeedAtlasRoundedGramCertificate",
           "import Mathlib.Tactic.FinCases","import Lean.Util.CollectAxioms","",
           "@[expose] public section","set_option autoImplicit false","set_option warningAsError true",
           "set_option maxHeartbeats 0","set_option maxRecDepth 100000","open Matrix",f"namespace {ns}",
           "open NormalGram.Seed0 (length)","",
           f"/-- Integer rounded matrix from projected packet SHA256 {packet_sha}. -/",
           f"def numerator : Matrix (Fin {m}) (Fin {n}) ℤ := {mat(a)}","",
           f"def factor : Matrix (Fin {m}) (Fin {m}) ℤ := {mat(f)}","",
           f"def cert : Certificate {m} {n} := ⟨numerator,factor,{data['scale']},{rat(data['s'])},{rat(data['bound'])},{rat(data['delta'])}⟩",
           "theorem scalar_checked : cert.scalarCheck := by decide +kernel",""]
    for i in range(m):
        parts.append(f"theorem row{i:02} : ∀ j : Fin {m}, cert.entryCheck {i} j := by decide +kernel")
    parts.extend([f"theorem entries_checked (i j : Fin {m}) : cert.entryCheck i j := by",
                  "  fin_cases i",*[f"  · exact row{i:02} j" for i in range(m)],"",
                  f"theorem bound_eq : cert.c = ({rat(data['bound'])}:ℚ) := rfl",
                  f"theorem rounded_bound (x : Fin {n} → ℝ) : length (realMatrix cert.numerator cert.denominator *ᵥ x) ≤ (cert.c:ℝ)*length x :=",
                  "  cert.operator_bound scalar_checked entries_checked x",
                  "#print axioms rounded_bound","run_cmd do",
                  "  for ax in ← Lean.collectAxioms ``rounded_bound do",
                  "    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError \"unexpected axiom {ax}\"",
                  f"end {ns}",""])
    output=path/(mod+".lean");output.write_text("\n".join(parts))
    return {"module":PREFIX+"."+mod,"source_sha256":hashlib.sha256(output.read_bytes()).hexdigest(),
            "theorem":ns+".rounded_bound","shape":[m,n],"bound":data["bound"]}


def generate(packet_path,out):
    raw=packet_path.read_bytes();sha=hashlib.sha256(raw).hexdigest();p=json.loads(gzip.decompress(raw))
    out.mkdir(parents=True,exist_ok=True)
    blocks={"LeftFactor":p["left"]["L"],"LeftRounded":p["left"]["W0_round"],
            "RawFourth":p["raw4"]["raw"],"ProjectedThird":p["third"]["projected"],
            "ProjectedFourth":p["fourth"]["projected"]}
    data={"scope":"Source-bound rounded Gram matrix only; actual Lean checks required and no physical claim",
          "seed":p["seed"],"packet_sha256":sha,"modules":[emit(p["seed"],label,c,sha,out) for label,c in blocks.items()]}
    (out/"manifest.json").write_text(json.dumps(data,indent=2)+"\n")
    return data


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("packet",type=Path);ap.add_argument("out",type=Path)
    a=ap.parse_args();d=generate(a.packet,a.out);print("seed",d["seed"],"modules",len(d["modules"]))
