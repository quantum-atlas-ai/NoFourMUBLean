"""Transport cached computations into exact original Seed1 Rows certificates.

Only pass lemmas are replaced. All original hints, bit tables, row theorem types,
and joined-row assembly are unchanged, and each transformed source is hashed.
"""
import argparse,hashlib,json,re
from pathlib import Path
from export_seed1_stagec_pairs import piece_proof

PREFIX="KernelAtlas.Seed1Check.PhysicalPairs"
NS="NoFourMUBs."+PREFIX

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def generate(original,out,start,stop):
    assert 0<=start<stop<=783
    dst=out/PREFIX.replace(".","/");dst.mkdir(parents=True,exist_ok=True)
    bridge=f"""import {PREFIX}.OrderedRows
import KernelAtlas.Seed1Check.CachedLabels.Binding
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace {NS}
open NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.Seed1Check.PhysicalColor (orth cross)
open NoFourMUBs.KernelAtlas.Seed1Check.CachedLabels (cache binding_eq)

def cachedPair (i : Nat) (o u : Nat → Nat) (j : Nat) : Bool :=
  let A := labs2.getD i labD
  let B := labs2.getD j labD
  let a := CachedJoint.unpack (cache i)
  let b := CachedJoint.unpack (cache j)
  (((orth i).testBit j && (orth j).testBit i) || edgeOB tab pq A B ||
      CachedJoint.jointOB tab cfg pq t2cfg tq2 A B a b (o j)) &&
  (((cross i).testBit j && (cross j).testBit i) || edgeUB tab pq A B ||
      CachedJoint.jointUB tab cfg pq t2cfg tq2 A B a b (u j))

theorem cachedPair_eq (i : Nat) (o u : Nat → Nat) (j : Nat)
    (hi : i < 783) (hj : j < 783) : cachedPair i o u j = checkPair i o u j := by
  simp only [cachedPair,checkPair,NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.decision,
    binding_eq i (Nat.zero_le _) hi,binding_eq j (Nat.zero_le _) hj,
    CachedJoint.unpack_pack,CachedJoint.jointO_eq,CachedJoint.jointU_eq]

private theorem cached_allNat_intro {{n : Nat}} {{f : Nat → Bool}}
    (h : ∀ i < n, f i=true) : allNat n f=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n && allNat n f)=true
    exact Bool.and_eq_true_iff.mpr ⟨h _ (by omega),ih (fun i hi => h i (by omega))⟩

/-- The cached segment checks precisely the original ordered pair predicates;
the bound states that both labels belong to the checked original cache. -/
theorem cached_segment (i : Nat) (o u : Nat → Nat) (lo count : Nat)
    (hi : i<783) (hbound : i+lo+count≤783)
    (h : segment (fun k => cachedPair i o u (i+k)) lo count) :
    segment (fun k => checkPair i o u (i+k)) lo count := by
  change allNat count (fun k => checkPair i o u (i+(lo+k)))=true
  apply cached_allNat_intro
  intro k hk
  have e := allNat_spec h k hk
  change cachedPair i o u (i+(lo+k))=true at e
  rwa [cachedPair_eq i o u _ hi (by omega)] at e

#print axioms cached_segment
run_cmd do
  for ax in ← Lean.collectAxioms ``cached_segment do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end {NS}
"""
    f=dst/"CachedBridge.lean";f.write_text(bridge)
    jobs=[dict(module=PREFIX+".CachedBridge",source_sha256=sha(f))]
    srcroot=original/PREFIX.replace(".","/")/"Rows"
    dstroot=dst/"Rows";dstroot.mkdir(exist_ok=True)
    for i in range(start,stop):
        tag=f"Row{i:03}"
        src=srcroot/(tag+".lean");s=src.read_text()
        assert s.startswith("import "+PREFIX+".OrderedRows\n")
        s=s.replace("import "+PREFIX+".OrderedRows\n","import "+PREFIX+".CachedBridge\n",1)
        pattern=rf'(private theorem pass\d+ :\s+segment \(fun k => checkPair {i} oHint uHint \({i}\+k\)\) (\d+) (\d+) := by\n)  decide \+kernel'
        def repl(m):
            lo,count=map(int,m.groups()[1:]);assert i+lo+count<=783 and count>0
            return m[1]+f"  exact cached_segment {i} oHint uHint {lo} {count} (by decide) (by decide) (by decide +kernel)"
        s,n=re.subn(pattern,repl,s);assert n==(783-i+15)//16,(i,n)
        # Verify that only the import and each proof body changed.
        reverted=re.sub(r'  exact cached_segment \d+ oHint uHint \d+ \d+ \(by decide\) \(by decide\) \(by decide \+kernel\)',"  decide +kernel",s)
        assert reverted.replace("import "+PREFIX+".CachedBridge\n","import "+PREFIX+".OrderedRows\n",1)==src.read_text()
        f=dstroot/(tag+".lean");f.write_text(s)
        jobs.append(dict(module=PREFIX+".Rows."+tag,source_sha256=sha(f),original_source_sha256=sha(src),row=i))
    # Every block aggregates exactly the source range, not a substitute graph.
    for lo in range(start,stop,24):
        hi=min(lo+24,stop)
        if lo%24 or hi-lo!=24:continue
        tag=f"Block{lo:03}";src=srcroot/(tag+".lean")
        if src.exists():
            f=dstroot/(tag+".lean");f.write_bytes(src.read_bytes())
            jobs.append(dict(module=PREFIX+".Rows."+tag,source_sha256=sha(f),original_source_sha256=sha(src),rows=[lo,hi]))
    m=dict(scope="original Seed1 exact graph and row types; cache transport only",start=start,stop=stop,modules=jobs)
    (out/"cached-row-manifest.json").write_text(json.dumps(m,indent=2)+"\n")
    return m
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("original",type=Path);p.add_argument("out",type=Path);p.add_argument("--start",type=int,required=True);p.add_argument("--stop",type=int,required=True)
    a=p.parse_args();print(json.dumps(generate(a.original,a.out,a.start,a.stop),indent=2))
