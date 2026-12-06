"""Generate exact label caches for a fixed original Stage C physical input.

The exact Python integers are candidates.  The emitted Lean bridge independently
checks the complete packed record against the original definition at every index.
"""
import argparse,hashlib,json
from pathlib import Path

from replay_seed_stagec_precision import source_parameters
from emit_seed_physical_rows import load_graph
from export_sc175_pair_checks import search_tree

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def li(v):return "["+", ".join(v)+"]"
def nat(v):
    assert isinstance(v,int) and v>=0
    return str(v)
def zp(v):
    return f"({max(0,int(v))}, {max(0,-int(v))})"
def packed(checker,data,w):
    KJ=checker.KJ
    par,tc,W0,EU,EP=(data[k] for k in ("par","tc","W0","EU","EP"))
    N,Yt,Jt,Rt,Bt=KJ.label_data(par,tc,W0,EU,EP,w)
    assert all(sum(row)==0 for row in Jt)
    # Original BtZ uses offset Tp, the signed result is equal because the
    # exact sum of Jt over six rows is zero.
    assert Bt==[[sum(tc.Tp[k][j][i]*Jt[i][j] for j in range(6)) for k in range(4)]for i in range(6)]
    sq=[KJ.isqU(x) for x in N]
    assert all(x<=y*y for x,y in zip(N,sq))
    assert all((n-par.SIX_Z2)==v for n,v in zip(N,Yt))
    vals=[li(nat(x) for x in N),li(nat(x) for x in sq)]
    vals.extend(li(li(zp(int(x)) for x in row) for row in tbl) for tbl in (Jt,Rt,Bt))
    return "⟨true, "+", ".join(vals)+"⟩"

def tree(lo,hi):
    if lo+1==hi:return f"entry{lo:04}"
    mid=(lo+hi)//2
    return f"(if i < {mid} then {tree(lo,mid)} else {tree(mid,hi)})"
def generate(upstream,numeric,out,seed,trace,trace_sha,start,stop,rows,data_batch=16,check_batch=8):
    assert data_batch>0 and check_batch>0
    checker,data,labels=source_parameters(upstream,numeric,96,seed,trace,trace_sha)
    assert 0<=start<stop<=len(labels)
    prefix=f"KernelAtlas.Seed{seed}Check.CachedLabels"
    phys=f"KernelAtlas.Seed{seed}Check.PhysicalPairs"
    ns="NoFourMUBs."+prefix
    dest=out/prefix.replace(".","/");dest.mkdir(parents=True,exist_ok=True)
    header=f"""set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace {ns}
open NoFourMUBs.KernelAtlas NoFourMUBs.{phys}
open NoFourMUBs.KernelAtlas.CachedJoint (Packed pack labelData)
"""
    imports=f"import {phys}.Input\nimport KernelAtlas.X.SC175.UpperPairs.CachedJoint\n"
    end=f"\nend {ns}\n"
    modules=[]
    def write(tag,text):
        f=dest/(tag+".lean");f.write_text(text);modules.append(dict(module=prefix+"."+tag,source_sha256=sha(f)))
    # 16-record leaves stay small.  Lookup nodes never expand irrelevant rows.
    tags=[]
    for lo in range(start,stop,data_batch):
        hi=min(lo+data_batch,stop);tag=f"Data{lo:04}";tags.append(tag)
        text="\n".join(f"def entry{i:04} : Packed := {packed(checker,data,labels[i][0])}" for i in range(lo,hi))
        write(tag,imports+header+text+end)
    write("Table","".join(f"import {prefix}.{tag}\n" for tag in tags)+header+
          f"def cache (i : Nat) : Packed := if {start} ≤ i ∧ i < {stop} then {tree(start,stop)} else ⟨false, [], [], [], [], []⟩\n"+
          "def binding (i : Nat) : Bool := decide (cache i = pack (labelData tab cfg t2cfg (labs2.getD i labD)))\n"+end)
    checks=[]
    for lo in range(start,stop,check_batch):
        hi=min(lo+check_batch,stop);tag=f"Check{lo:04}";checks.append(tag)
        text=f"theorem checked{lo:04} : allNat {hi-lo} (fun k => binding ({lo}+k)) = true := by decide +kernel\n"
        write(tag,f"import {prefix}.Table\n"+header+text+end)
    body=f"""theorem binding_eq (i : Nat) (hl : {start}≤i) (hh : i<{stop}) :
    cache i = pack (labelData tab cfg t2cfg (labs2.getD i labD)) := by
"""
    for lo in range(start,stop,check_batch):
        hi=min(lo+check_batch,stop)
        body+=f"""  by_cases h{lo:04} : i < {hi}
  · have h := allNat_spec checked{lo:04} (i-{lo}) (by omega)
    rw [show {lo}+(i-{lo})=i by omega] at h
    exact of_decide_eq_true h
"""
    body+="  omega\n"
    write("Binding","".join(f"import {prefix}.{tag}\n" for tag in checks)+
          "import Lean.Util.CollectAxioms\n"+header+body+
          """#print axioms binding_eq
run_cmd do
  for ax in ← Lean.collectAxioms ``binding_eq do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
"""+end)
    if rows:
        records,_,n,source=load_graph(numeric,seed,trace_sha)
        assert n==len(labels)
        for i in rows:
            r=records[i];assert start<=i<stop
            tag=f"PilotRow{i:04}"
            # Preserve the existing single-pilot declarations; multiple rows
            # need disjoint namespaces despite sharing the same cache binding.
            local_ns=ns if len(rows)==1 else f"{ns}.{tag}"
            local_open="" if local_ns==ns else f"namespace {tag}\n"
            local_end="" if local_ns==ns else f"\nend {tag}\n"
            # One bounded segment for an apples-to-apples exact replay.
            a=max(i,start);b=stop
            hints=[]
            for typ,name in (("O","oHint"),("U","uHint")):
                entries=sorted((int(j),int(k)) for j,k in r["joint_hints"][typ].items())
                hints.append(f"def keep{typ} : Nat := {hex(r['retained'][typ])}")
                hints.append(f"def {name} ({'j' if entries else '_'} : Nat) : Nat := {search_tree(entries)}")
            body="\n".join(hints)+f"""
def fast (k : Nat) : Bool :=
  CachedJoint.rowDecision tab cfg pq t2cfg tq2 labs2 cache keepO keepU {i} ({a}+k) (oHint ({a}+k)) (uHint ({a}+k))
def original (k : Nat) : Bool :=
  NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.rowDecision tab cfg pq t2cfg tq2 labs2 keepO keepU {i} ({a}+k) (oHint ({a}+k)) (uHint ({a}+k))
theorem checked_fast : allNat {b-a} fast = true := by decide +kernel
theorem original_checked (k : Nat) (hk : k<{b-a}) : original k = true := by
  have h := allNat_spec checked_fast k hk
  change CachedJoint.rowDecision tab cfg pq t2cfg tq2 labs2 cache keepO keepU {i} ({a}+k)
    (oHint ({a}+k)) (uHint ({a}+k)) = true at h
  rw [CachedJoint.rowDecision_eq tab cfg pq t2cfg tq2 labs2 cache keepO keepU {i} ({a}+k)
    (oHint ({a}+k)) (uHint ({a}+k)) (binding_eq {i} (by decide) (by decide))
    (binding_eq ({a}+k) (by omega) (by omega))] at h
  exact h
#print axioms original_checked
run_cmd do
  for ax in ← Lean.collectAxioms ``original_checked do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
"""
            write(tag,f"import {prefix}.Binding\nimport Lean.Util.CollectAxioms\n"+header+local_open+body+local_end+end)
            write(tag+"Direct",f"import {prefix}.{tag}\n"+header+
                  local_open+f"theorem baseline_checked : allNat {b-a} {local_ns}.original = true := by decide +kernel\n"+local_end+end)
    m=dict(seed=seed,trace_sha256=trace_sha,source_sha256={f:sha(numeric/f)for f in ("Data.lean","T2Data.lean","L2Data.lean")},start=start,stop=stop,pilot_rows=rows,modules=modules)
    (out/"cache-manifest.json").write_text(json.dumps(m,indent=2)+"\n")
    return m

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("upstream","numeric","out","trace"):p.add_argument(k,type=Path)
    p.add_argument("--seed",type=int,required=True);p.add_argument("--trace-sha256",required=True)
    p.add_argument("--start",type=int,required=True);p.add_argument("--stop",type=int,required=True)
    p.add_argument("--row",type=int,action="append",default=[])
    p.add_argument("--data-batch",type=int,default=16);p.add_argument("--check-batch",type=int,default=8)
    a=p.parse_args();print(json.dumps(generate(a.upstream,a.numeric,a.out,a.seed,a.trace,a.trace_sha256,a.start,a.stop,a.row,a.data_batch,a.check_batch),indent=2))
