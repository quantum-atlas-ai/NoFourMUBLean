"""Generate shared-check Lean rows for original zero-winding T0 transfers.

Nonzero windings are explicitly recorded as excluded; use the existing
endpoint generator for those. Exact Gram and geometry are also rechecked by
the generic Lean consumer, never accepted merely on Python success.
"""
import argparse
import hashlib
import json
from pathlib import Path
from fractions import Fraction as F

from atlas_affine_transfers import ARCHIVE_SHA, check_one, inverse, read_atlas, read_seed, read_dyadic
from export_atlas_transfer_shard import keys, geometry_digest


def lit(v):
    q=F(v)
    return str(q.numerator) if q.denominator==1 else f"({q.numerator}/{q.denominator})"


def vec(row):return "!["+", ".join(map(lit,row))+"]"

def mat(rows):return "!["+",\n    ".join(map(vec,rows))+"]"

def chart(s):
    c,m,r,o=s
    return f"⟨{vec(c)}, {mat(m)}, {lit(r)}, {o}⟩"


def emit(raw,start,stop,output):
    items=keys(raw,start,stop)
    skipped=[r for r in items if any(r[4])]
    items=[r for r in items if not any(r[4])]
    tag=f"Shard{start}to{stop}"
    ns=f"MUB6Joint.MixedFourier.AffineCaps.CompactT0.{tag}"
    chunks=["import MUB6Joint.Mixed.CompactT0","import Mathlib.Tactic.FinCases",
            "import Lean.Util.CollectAxioms","","set_option autoImplicit false",
            "set_option warningAsError true","set_option maxHeartbeats 0",
            "set_option maxRecDepth 100000","",f"namespace {ns}",
            "open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer",
            "open QatlibOpenQuestions.MUB6.SeedAtlas",""]
    charts=sorted({i for src,_,_,dst,_ in items for i in (src,dst)})
    values={i:read_seed(raw["seeds"][i]) for i in charts}
    for i in charts:chunks.append(f"def chart{i} : RationalChart := {chart(values[i])}\n")
    inv={}
    names=[]
    for src,pos,group,dst,wind in items:
        cap=raw["seeds"][src]["caps"]["caps"][pos]
        if dst not in inv:inv[dst]=inverse(values[dst][1])
        k,f,p,m,lam,s=check_one(values[src],values[dst],inv[dst],wind,cap,F(0))
        h=read_dyadic(cap["h"])
        name=f"row{src}cap{pos}";names.append(name)
        physical="⟨"+", ".join(map(str,[*cap["v"],h.numerator,h.denominator]))+"⟩"
        chunks.append(f"def {name} : Row :=\n  ⟨{src}, {pos}, {group}, {dst}, chart{src}, chart{dst}, {physical},\n"
            f"    {vec([*cap['v'],-h])}, {mat(k)}, {mat(f)}, {vec(p)}, {lit(m)}, {lit(lam)}, {lit(s)}⟩\n")
    n=len(names)
    if n==0:raise ValueError("interval contains no zero-winding T0 rows")
    chunks.extend([f"def rows : Fin {n} → Row := !["+", ".join(names)+"]","",
        f"theorem checked : ∀ i : Fin {n}, (rows i).Check := by",
        ("  intro i; fin_cases i; decide +kernel" if n==1 else "  intro i; fin_cases i <;> decide +kernel"),"",
        f"noncomputable def verified (i : Fin {n}) :",
        "    {p : ChartedEntry × Cap // p.1.Valid ∧ NamesCap p.1 p.2} :=",
        "  (rows i).verified (checked i)","",
        f"theorem all_valid (i : Fin {n}) : (verified i).val.1.Valid ∧ NamesCap (verified i).val.1 (verified i).val.2 :=",
        "  (verified i).property","",
        "#print axioms all_valid","run_cmd do",
        "  for n in [``checked, ``all_valid] do",
        "    for a in ← Lean.collectAxioms n do",
        "      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError \"unexpected axiom {a}\"",
        f"end {ns}",""])
    output.write_text("\n".join(chunks))
    return {"scope":"exact zero-winding original T0 rows; actual Lean proof required",
            "atlas_sha256":ARCHIVE_SHA,"source_range":[start,stop],"entries":items,"nonzero_winding_excluded":skipped,
            "source_sha256":hashlib.sha256(output.read_bytes()).hexdigest(),"geometry_sha256":[geometry_digest(raw,r) for r in items],
            "theorem":ns+".all_valid","count":n}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate",type=Path);p.add_argument("output",type=Path);p.add_argument("manifest",type=Path)
    p.add_argument("--start",type=int,required=True);p.add_argument("--stop",type=int,required=True)
    a=p.parse_args();raw=read_atlas(a.certificate)
    if not 0<=a.start<a.stop<=len(raw["seeds"]):p.error("invalid seed range")
    d=emit(raw,a.start,a.stop,a.output)
    a.manifest.write_text(json.dumps(d,indent=2)+"\n");print("rows",d["count"],"nonzero excluded",len(d["nonzero_winding_excluded"]))
