"""Generate exact direct-edge threshold candidates for a fixed published label table.

The radius sum has only a small number of possible values. The expensive
Rational thresholds can be checked once and used by an exact Int comparator.
Python arithmetic here is only witness generation, not a Lean proof.
"""
import argparse
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path


def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def inputs(numeric: Path):
    data = (numeric / "Data.lean").read_text()
    labs = (numeric / "L2Data.lean").read_text()
    # The source table format is pinned; reject unexpected or ambiguous fields.
    def rat(key):
        matches = re.findall(rf"^  {key} := \(\((-?\d+) : ℚ\) / (\d+)\)$", data, re.M)
        if len(matches) != 1:
            raise ValueError(f"ambiguous source field {key}: {len(matches)}")
        return Fraction(*map(int, matches[0]))
    p = re.findall(r"^  p := (\d+)$", data, re.M)
    if len(p) != 1:
        raise ValueError("ambiguous original precision")
    t = labs.split("def labs2 : List Lab := [", 1)[1].split("]", 1)[0]
    rows = [tuple(map(int,m)) for m in re.findall(r"⟨(\d+), (\d+), (\d+), (\d+), (\d+), (\d+)⟩", t)]
    residue = re.sub(r"⟨\d+, \d+, \d+, \d+, \d+, \d+⟩|[\s,]", "", t)
    if residue or not rows or any(any(x>=192 for x in r[:5]) for r in rows):
        raise ValueError("unknown label source syntax")
    return int(p[0]),rat("pihi"),rat("s6lo"),rat("s6hi"),rat("epsU"),rows


def thresholds(p,pihi,s6lo,s6hi,epsu,rows):
    radii=sorted({r[-1] for r in rows})
    sums=sorted({a+b for a in radii for b in radii})
    out=[]
    for s in sums:
        corr=2*pihi*s6hi*Fraction(s,2**30)+6*epsu
        o=(corr*2**p)**2
        hi=((s6hi+corr)*2**p)**2
        lo=((s6lo-corr)*2**p)**2
        f=lambda q:q.numerator//q.denominator
        c=lambda q:-f(-q)
        a,b,d=f(o),f(hi),c(lo)
        assert a<=o<a+1 and b<=hi<b+1 and d-1<lo<=d
        out.append(dict(sum=s,orth_floor=a,cross_hi_floor=b,
                        cross_lo_ceil=d,cross_lo_enabled=s6lo-corr>0))
    return radii,out


def build(numeric: Path, output: Path):
    p,pihi,s6lo,s6hi,epsu,rows=inputs(numeric)
    radii,table=thresholds(p,pihi,s6lo,s6hi,epsu,rows)
    # Exact arithmetic spot check at the boundaries and their neighbors.
    for row in table:
        c=2*pihi*s6hi*Fraction(row["sum"],2**30)+6*epsu
        ro=(c*2**p)**2;rh=((s6hi+c)*2**p)**2;rl=((s6lo-c)*2**p)**2
        for z in {t+k for t in (row["orth_floor"],row["cross_hi_floor"],row["cross_lo_ceil"]) for k in (-2,-1,0,1,2)}:
            assert (ro<z)==(row["orth_floor"]<z)
            assert (rh<z or (s6lo-c>0 and z<rl))==(row["cross_hi_floor"]<z or (row["cross_lo_enabled"] and z<row["cross_lo_ceil"]))
    result=dict(scope="exact rational threshold witnesses only, generic Lean equality and original radius binding still pending",
                source_sha256={f:sha(numeric/f) for f in ("Data.lean","L2Data.lean")},
                precision=p,label_count=len(rows),radii=radii,thresholds=table,
                num_radius_sums=len(table))
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(result,indent=2)+"\n")
    return result


def emit_lean(result, seed: int, output: Path, batch: int = 64):
    """Emit exact threshold validity and original label radius binding.

    The arithmetic candidate depends on the separately audited DirectThreshold.
    Namespace and source identity remain explicit, with bounded label batches.
    """
    if batch <= 0:
        raise ValueError("batch must be positive")
    prefix=f"KernelAtlas.Seed{seed}Check.DirectThreshold"
    phys=f"KernelAtlas.Seed{seed}Check.PhysicalPairs"
    ns="NoFourMUBs."+prefix
    dest=output/prefix.replace(".","/")
    dest.mkdir(parents=True,exist_ok=True)
    mods=[]
    header=f"""
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace {ns}
open NoFourMUBs.KernelAtlas NoFourMUBs.{phys}
open NoFourMUBs.KernelAtlas.DirectThreshold (Threshold Valid)
"""
    def emit(tag,imports,body):
        p=dest/(tag+".lean")
        p.write_text("".join(f"import {x}\n" for x in imports)+header+body+f"\nend {ns}\n")
        mods.append(dict(module=prefix+"."+tag,source_sha256=sha(p)))
    table=result["thresholds"]
    radii=", ".join(map(str,result["radii"]))
    def tree(lo,hi):
        if lo+1==hi:
            r=table[lo]
            return f"(if s = {r['sum']} then ⟨{r['orth_floor']}, {r['cross_hi_floor']}, {r['cross_lo_ceil']}, {str(r['cross_lo_enabled']).lower()}⟩ else ⟨0,0,0,false⟩)"
        mid=(lo+hi)//2
        return f"(if s < {table[mid]['sum']} then {tree(lo,mid)} else {tree(mid,hi)})"
    emit("Table",[phys+".Input","KernelAtlas.X.SC175.UpperPairs.DirectThreshold"],f"""
def radii : List Nat := [{radii}]
def cuts (s : Nat) : Threshold := {tree(0,len(table))}
def radiusCheck (i : Nat) : Bool := decide ((labs2.getD i labD).sn ∈ radii)
def cutsCheck : Bool := radii.all fun a => radii.all fun b =>
  decide (Valid tab pq (a+b) (cuts (a+b)))
theorem cuts_checked : cutsCheck = true := by decide +kernel
theorem valid_of_radii (a b : Nat) (ha : a ∈ radii) (hb : b ∈ radii) :
    Valid tab pq (a+b) (cuts (a+b)) := by
  have h := List.all_eq_true.mp cuts_checked a ha
  exact of_decide_eq_true (List.all_eq_true.mp h b hb)
""")
    tags=[];n=result["label_count"]
    for lo in range(0,n,batch):
        hi=min(n,lo+batch);tag=f"Radius{lo:04}";tags.append(tag)
        emit(tag,[prefix+".Table"],f"theorem checked{lo:04} : allNat {hi-lo} (fun k => radiusCheck ({lo}+k)) = true := by decide +kernel\n")
    body=f"""theorem radius_mem (i : Nat) (hi : i < {n}) : (labs2.getD i labD).sn ∈ radii := by
"""
    for lo in range(0,n,batch):
        hi=min(n,lo+batch)
        body+=f"""  by_cases h{lo:04} : i < {hi}
  · have h := allNat_spec checked{lo:04} (i-{lo}) (by omega)
    rw [show {lo}+(i-{lo})=i by omega] at h
    exact of_decide_eq_true h
"""
    body+="  omega\n"
    body+=f"""
theorem valid_for (i j : Nat) (hi : i < {n}) (hj : j < {n}) :
    Valid tab pq ((labs2.getD i labD).sn+(labs2.getD j labD).sn)
      (cuts ((labs2.getD i labD).sn+(labs2.getD j labD).sn)) :=
  valid_of_radii _ _ (radius_mem i hi) (radius_mem j hj)

#print axioms valid_for
run_cmd do
  for ax in ← Lean.collectAxioms ``valid_for do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
"""
    emit("Binding",[prefix+"."+t for t in tags]+["Lean.Util.CollectAxioms"],body)
    m=dict(scope="unverified direct threshold table and original label radius bindings",seed=seed,source_sha256=result["source_sha256"],label_count=n,modules=mods)
    (output/"threshold-manifest.json").write_text(json.dumps(m,indent=2)+"\n")
    return m


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("numeric",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--seed",type=int)
    p.add_argument("--lean-out",type=Path)
    a=p.parse_args()
    r=build(a.numeric,a.output)
    print("labels",r["label_count"],"radii",len(r["radii"]),"thresholds",r["num_radius_sums"])
    if a.lean_out is not None:
        if a.seed is None:p.error("--lean-out requires --seed")
        emit_lean(r,a.seed,a.lean_out)
