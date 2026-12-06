"""Candidate compact two-endpoint rounded Gram certificate for every used T0 winding.

The finite arithmetic uses the pinned release and exact endpoint LDL/defect
checks. Reused real interpolation and physical consumers still require Lean.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
import hashlib,json
from pathlib import Path
from atlas_affine_transfers import ARCHIVE_SHA,PI_RANGE,check_one,inverse,read_atlas,read_seed,read_dyadic
from check_atlas_edge_closure import inventory
from export_atlas_transfer_shard import keys,geometry_digest
from export_compact_t0_shard import lit,vec,mat,chart
from preflight_t0_rounded_gram import rounded


def encode(x):
    if isinstance(x,F):return str(x)
    raise TypeError(type(x))

def emit(raw,items,out,tag):
    ns='MUB6Joint.MixedFourier.AffineCaps.RoundedT0Winding.'+tag
    lines=['import MUB6Joint.Mixed.RoundedT0Winding','import Mathlib.Tactic.FinCases','import Lean.Util.CollectAxioms','',
           'set_option autoImplicit false','set_option warningAsError true','set_option maxHeartbeats 0','set_option maxRecDepth 100000',
           'noncomputable section',f'namespace {ns}','open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer','open QatlibOpenQuestions.MUB6.SeedAtlas']
    ids=sorted({k for r in items for k in (r[0],r[3])});data={i:read_seed(raw['seeds'][i])for i in ids};inv={}
    for i in ids:lines.append(f'def chart{i} : RationalChart := {chart(data[i])}')
    names=[];checks=[]
    def witness(r):
        fact=[[F(x,r['scale'])for x in row]for row in r['factor']]
        return f'⟨{mat(fact)},{lit(r["cap_multiplier"])},{lit(r["sphere_multiplier"])},{lit(r["norm_bound"])},{lit(r["delta"])}⟩'
    for key in items:
        src,pos,group,dst,wind=key;cap=raw['seeds'][src]['caps']['caps'][pos];h=read_dyadic(cap['h']);normal=[*cap['v'],-h]
        assert cap['group_index']==group and raw['seeds'][src]['transfers'][group]['kind']=='T0' and any(wind)
        if dst not in inv:inv[dst]=inverse(data[dst][1])
        lo,hi=[rounded(check_one(data[src],data[dst],inv[dst],wind,cap,pi),normal) for pi in PI_RANGE]
        name=f'row{src}cap{pos}';names.append(name)
        phys='⟨'+', '.join(map(str,[*cap['v'],h.numerator,h.denominator]))+'⟩'
        lines.append(f'def {name} : Row :=\n  ⟨⟨{src},{group},{dst},{vec(wind)},chart{src},chart{dst},{mat(lo["target_map"])},{mat(hi["target_map"])}⟩,\n    {pos},{phys},{witness(lo)},{witness(hi)}⟩')
        checks.append({'entry':key,'geometry_sha256':geometry_digest(raw,key),'endpoints':[lo,hi]})
    n=len(names)
    lines += [f'def rows : Fin {n} → Row := !['+', '.join(names)+']',
      f'theorem geometry (i : Fin {n}) : (rows i).geometry.Check := by fin_cases i <;> decide +kernel',
      f'theorem checked (i : Fin {n}) : (rows i).Check := by fin_cases i <;> decide +kernel',
      f'theorem all_valid (i : Fin {n}) : (rows i).charted.Valid ∧ NamesCap (rows i).charted (rows i).physicalCap :=',
      '  ⟨(rows i).valid (geometry i) (checked i), (rows i).named (checked i)⟩',
      '#print axioms all_valid','run_cmd do','  for d in [``geometry,``checked,``all_valid] do','    for ax in ← Lean.collectAxioms d do','      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"',f'end {ns}','']
    out.write_text('\n'.join(lines));return {'module':'MUB6Joint.Mixed.RoundedT0Winding.'+tag,'source_sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'entries':checks}


def run(atlas,out,shard_size=8):
    raw=read_atlas(atlas);n,adj,counts,rows=inventory(atlas)
    seen={n};todo=[n]
    while todo:
        u=todo.pop()
        for v in adj[u]-seen:seen.add(v);todo.append(v)
    items=[r for r in keys(raw,0,n)if r[0] in seen];nonzero=[r for r in items if any(r[4])]
    assert len(seen)==2758 and len(items)==13519 and len(nonzero)==87
    d=out/'MUB6Joint/Mixed/RoundedT0Winding';d.mkdir(exist_ok=True,parents=True);shards=[]
    for lo in range(0,len(nonzero),shard_size):
        tag=f'Shard{lo:03}';shards.append(emit(raw,nonzero[lo:lo+shard_size],d/(tag+'.lean'),tag))
    report={'scope':'exact original retained T0 endpoint rounded Gram candidates; no Lean/physical proof','atlas_sha256':ARCHIVE_SHA,'retained':len(seen)-1,'zero_count':len(items)-len(nonzero),'nonzero_count':len(nonzero),'nonzero_sources':len({r[0]for r in nonzero}),'nonzero_targets':len({r[3]for r in nonzero}),'patterns':{' '.join(map(str,k)):v for k,v in Counter(tuple(x[4])for x in nonzero).items()},'shards':shards}
    (out/'manifest.json').write_text(json.dumps(report,default=encode,indent=2)+'\n');print('T0',len(items),'87 nonzero,',len(shards),'shards;',sum(len(s['entries'])*2 for s in shards),'exact endpoint candidates')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('atlas',type=Path);p.add_argument('out',type=Path);p.add_argument('--shard-size',type=int,default=8);a=p.parse_args();assert a.shard_size>0;run(a.atlas,a.out,a.shard_size)
