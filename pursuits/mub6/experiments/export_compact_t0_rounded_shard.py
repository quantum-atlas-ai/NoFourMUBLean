"""Emit compact original zero-winding T0 rounded-Gram Lean shards.

The source geometry is the pinned atlas. The rounded factor is only accepted
after the generic Lean entry-defect and strict-margin check.
"""
import argparse
import hashlib
import json
from pathlib import Path

from atlas_affine_transfers import read_atlas, read_seed, read_dyadic, ARCHIVE_SHA
from export_compact_t0_shard import lit, vec, mat, chart
from preflight_t0_rounded_gram import run
from fractions import Fraction as F


def emit(raw,start,stop,output):
    witness=run(raw,start,stop);rows=witness["checks"];n=len(rows)
    if n==0:raise ValueError("no zero-winding caps")
    ns=f"MUB6Joint.MixedFourier.AffineCaps.CompactT0.RoundedShard{start}to{stop}"
    chunks=["import MUB6Joint.Mixed.RoundedT0","import Mathlib.Tactic.FinCases",
            "import Lean.Util.CollectAxioms","","set_option autoImplicit false",
            "set_option warningAsError true","set_option maxHeartbeats 0",
            "set_option maxRecDepth 100000","",f"namespace {ns}",
            "open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer",
            "open QatlibOpenQuestions.MUB6.SeedAtlas",""]
    ids=sorted({i for r in rows for i in (r["entry"][0],r["entry"][3])})
    for i in ids:chunks.append(f"def chart{i} : RationalChart := {chart(read_seed(raw['seeds'][i]))}\n")
    names=[]
    for r in rows:
        src,pos,group,dst,_=r["entry"];cap=raw["seeds"][src]["caps"]["caps"][pos];h=read_dyadic(cap["h"])
        f=[[F(v,r["scale"])for v in row]for row in r["factor"]]
        name=f"row{src}cap{pos}";names.append(name)
        phys="⟨"+", ".join(map(str,[*cap["v"],h.numerator,h.denominator]))+"⟩"
        chunks.append(f"def {name} : RoundedRow :=\n  ⟨⟨{src}, {pos}, {group}, {dst}, chart{src}, chart{dst}, {phys},\n"
                      f"    {vec([*cap['v'],-h])}, {mat(r['target_map'])}, {mat(f)}, ![1,1,1,1,1], {lit(r['cap_multiplier'])}, {lit(r['sphere_multiplier'])}, {lit(r['norm_bound'])}⟩, {lit(r['delta'])}⟩\n")
    chunks.extend([f"def rows : Fin {n} → RoundedRow := !["+", ".join(names)+"]","",
                   f"theorem checked : ∀ i : Fin {n}, (rows i).Check := by",
                   "  intro i; fin_cases i; decide +kernel" if n==1 else "  intro i; fin_cases i <;> decide +kernel","",
                   f"noncomputable def verified (i : Fin {n}) :",
                   "    {p : ChartedEntry × Cap // p.1.Valid ∧ NamesCap p.1 p.2} :=",
                   "  (rows i).verified (checked i)","",
                   f"theorem all_valid (i : Fin {n}) : (verified i).val.1.Valid ∧ NamesCap (verified i).val.1 (verified i).val.2 :=",
                   "  (verified i).property","",
                   "#print axioms all_valid","run_cmd do","  for n in [``checked,``all_valid] do",
                   "    for a in ← Lean.collectAxioms n do",
                   "      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError \"unexpected axiom {a}\"",
                   f"end {ns}",""])
    output.write_text("\n".join(chunks))
    return {"scope":"rounded Gram candidate source; actual Lean proof separate","atlas_sha256":ARCHIVE_SHA,
            "source_range":[start,stop],"entries":[r["entry"] for r in rows],
            "geometry_sha256":[r["geometry_sha256"]for r in rows],"nonzero_windings_excluded":witness["nonzero_windings_excluded"],
            "source_sha256":hashlib.sha256(output.read_bytes()).hexdigest(),"theorem":ns+".all_valid","count":n,
            "max_scale":max(r["scale"]for r in rows)}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("certificate","output","manifest"):p.add_argument(n,type=Path)
    p.add_argument("--start",type=int,required=True);p.add_argument("--stop",type=int,required=True)
    a=p.parse_args();raw=read_atlas(a.certificate)
    if not 0<=a.start<a.stop<=len(raw["seeds"]):p.error("invalid source range")
    report=emit(raw,a.start,a.stop,a.output);a.manifest.write_text(json.dumps(report,indent=2)+"\n")
    print("rows",report["count"],"max scale",report["max_scale"])
