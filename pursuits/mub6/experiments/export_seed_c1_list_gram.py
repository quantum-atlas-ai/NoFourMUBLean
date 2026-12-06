"""Emit the same projected-packet integer matrices using linear list dot products.

The new checker uses exact rational arithmetic and exports the same real-matrix
operator statement via ListCertificate.toCert. No physical binding is implied.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
from export_seed_c1_rounded_gram import PREFIX, rat


def rows(a):
    return "![" + ",\n  ".join("[" + ",".join(map(str,r)) + "]" for r in a) + "]"


def emit(seed,label,data,digest,out):
    a,f=data["numerator"],data["factor"]
    m,n=len(a),len(a[0]); assert data["scale"]==2**20
    assert len(f)==m and all(len(r)==n for r in a) and all(len(r)==m for r in f)
    assert all(type(x)==int for r in a+f for x in r)
    mod=f"SeedAtlasSeed{seed:04}ListGram{label}"
    ns=f"QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed{seed:04}.List{label}"
    s=["module",f"public import {PREFIX}.SeedAtlasRoundedGramList",
       "import Mathlib.Tactic.FinCases","import Lean.Util.CollectAxioms","",
       "@[expose] public section","set_option autoImplicit false","set_option warningAsError true",
       "set_option maxHeartbeats 0","set_option maxRecDepth 100000","open Matrix",f"namespace {ns}",
       "open NormalGram.Seed0 (length)","",
       f"/-- Original packet SHA256 {digest}; unchanged integer rows. -/",
       f"def numeratorRows : Fin {m} → List ℤ := {rows(a)}",
       f"def factorRows : Fin {m} → List ℤ := {rows(f)}",
       f"def cert : ListCertificate {m} {n} := ⟨numeratorRows,factorRows,{data['scale']},{rat(data['s'])},{rat(data['bound'])},{rat(data['delta'])}⟩",
       "theorem lengths_checked : cert.rowLengths := by decide +kernel",
       "theorem scalar_checked : cert.toCert.scalarCheck := by decide +kernel"]
    s += [f"theorem row{i:02} : ∀ j : Fin {m}, cert.entryCheck {i} j := by decide +kernel" for i in range(m)]
    s += [f"theorem entries_checked (i j : Fin {m}) : cert.entryCheck i j := by","  fin_cases i"]
    s += [f"  · exact row{i:02} j" for i in range(m)]
    s += [f"theorem bound_eq : cert.toCert.c = ({rat(data['bound'])}:ℚ) := rfl",
          f"theorem rounded_bound (x : Fin {n} → ℝ) : length (realMatrix cert.toCert.numerator cert.toCert.denominator *ᵥ x) ≤ (cert.toCert.c:ℝ)*length x :=",
          "  cert.toCert.operator_bound scalar_checked (cert.checked lengths_checked entries_checked) x",
          "#print axioms rounded_bound","run_cmd do",
          "  for ax in ← Lean.collectAxioms ``rounded_bound do",
          "    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError \"unexpected axiom {ax}\"",
          f"end {ns}",""]
    p=out/(mod+".lean");p.write_text("\n".join(s))
    return dict(module=PREFIX+"."+mod,source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
                theorem=ns+".rounded_bound",shape=[m,n],bound=data["bound"])


def generate(packet,out):
    raw=packet.read_bytes();p=json.loads(gzip.decompress(raw));digest=hashlib.sha256(raw).hexdigest()
    out.mkdir(parents=True,exist_ok=True)
    blocks={"LeftFactor":p["left"]["L"],"LeftRounded":p["left"]["W0_round"],
            "RawFourth":p["raw4"]["raw"],"ProjectedThird":p["third"]["projected"],
            "ProjectedFourth":p["fourth"]["projected"]}
    r=dict(scope="Unchanged packet matrix entries and exact list arithmetic; physical binding separate",
           seed=p["seed"],packet_sha256=digest,modules=[emit(p["seed"],label,c,digest,out) for label,c in blocks.items()])
    (out/"manifest.json").write_text(json.dumps(r,indent=2)+"\n")
    return r


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("packet",type=Path);ap.add_argument("output",type=Path)
    a=ap.parse_args();print(generate(a.packet,a.output))
