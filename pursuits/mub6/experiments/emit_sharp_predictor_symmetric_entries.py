"""Canonical adjacent-swap transport for all original ordered T3/T4 entries."""
import argparse,gzip,hashlib,itertools,json,shutil
from pathlib import Path
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def vec(xs):return "!["+",".join(map(str,xs))+"]"
def tup(xs):return xs[-1] if len(xs)==1 else "("+xs[0]+","+tup(xs[1:])+")"
def emit(kind,plan,source,generic,out):
    p=json.load(gzip.open(plan,'rt'))["matrices"][kind.lower()]
    n=3 if kind=="T3"else 4;width=4**n;count=20 if n==3 else 35
    order="CubicDirections"if n==3 else "QuarticDirections";w=kind.lower()
    idx=list(itertools.product(range(4),repeat=n));lookup={v:i for i,v in enumerate(idx)}
    canonical=list(sorted(set(tuple(sorted(x))for x in idx)));assert len(canonical)==count
    rank={x:i for i,x in enumerate(canonical)}
    paths=[]
    for x in idx:
        a=list(x);s=[]
        for end in range(n-1,0,-1):
            for j in range(end):
                if a[j]>a[j+1]:s.append(j);a[j],a[j+1]=a[j+1],a[j]
        assert tuple(a)==tuple(sorted(x))
        paths.append(s)
    for name in ("raw_num","raw_error_num"):
        assert all(row[i]==row[lookup[tuple(sorted(x))]] for row in p[name]for i,x in enumerate(idx))
    out.mkdir(parents=True,exist_ok=True);m=json.loads((source/"manifest.json").read_text())["modules"];reg={}
    def put(stem,name,src,deps):
        f=out/(stem+".lean");f.write_text(src);reg[stem]={"module":name,"source_sha256":sha(f),"deps":deps}
    # Generic box permutation module is identical in both lanes, never silently merged.
    shutil.copyfile(generic,out/"PredictorBoxSymmetry.lean")
    reg["PredictorBoxSymmetry"]={"module":"MUB6Joint.PredictorBoxSymmetry","source_sha256":sha(generic),"deps":[]}
    shutil.copyfile(source/(kind+"Check.lean"),out/(kind+"Check.lean"));reg[kind+"Check"]=m[kind+"Check"]
    R=f"MUB6Joint.Seed3SharpActual.{kind}.Physical"
    header=f"""import MUB6Joint.PredictorBoxSymmetry
import {R}.Check
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Matrix QatlibOpenQuestions.MUB6.SeedAtlas
open SharpRawTensor SharpRawTensor.Rounded Orientation
namespace {R}
open MUB6Joint.Seed3SharpActual.{kind} (rawCols errCols)
open SharpRawTensor.Seed3 (inputBox h2Box)
open FirstHessian.Seed3.Fine (h2Ref)
open NormalBasis (Cell)
"""
    h=header+"""
theorem h2_ref_symm : ∀ p : Cell, ∀ i j : Fin 4,
    h2Ref p (HessianTensorTransport.order (i,j))=h2Ref p (HessianTensorTransport.order (j,i)) := by decide +kernel
theorem h2_box_symm (p : Cell) (i j : Fin 4) :
    h2Box p (HessianTensorTransport.order (i,j))=h2Box p (HessianTensorTransport.order (j,i)) := by
  apply rball_ext
  · exact h2_ref_symm p i j
  · rfl

theorem input_symm (p : StoredJacobian.P) (k : Fin 6) (i j : Fin 4) :
    inputBox.h p k i j=inputBox.h p k j i := by
  change h2Box ((StoredJacobian.rows p).1,k) (HessianTensorTransport.order (i,j))-
    h2Box ((StoredJacobian.rows p).2,k) (HessianTensorTransport.order (i,j))=_
  rw [h2_box_symm,h2_box_symm]

"""
    names=list('abcd'[:n])
    h+=f'def step (s : Fin {n-1}) (j : Fin {width}) : Fin {width} :=\n'
    h+=f'  let {tup(names)} := {order}.order.symm j\n'
    h+='  '+('if s=0 then ' if n>2 else '')
    swaps=[]
    for k in range(n-1):
        v=names.copy();v[k],v[k+1]=v[k+1],v[k];swaps.append(tup(v))
    h+=f'{order}.order {swaps[0]}'
    for k in range(1,n-1):
        h+='\n  else '+(f'if s={k} then 'if k<n-2 else '')+f'{order}.order {swaps[k]}'
    h+='\n'
    # Keep exact source tuple pattern and order equality, not an index arithmetic approximation.
    h+=f'''
theorem step_box (s : Fin {n-1}) (j : Fin {width}) (i : Fin 30) :
    rawBox inputBox .{w} i j=rawBox inputBox .{w} i (step s j) := by
  obtain ⟨{','.join(names)}⟩ := {order}.order.symm j
  have e : {order}.order {tup(names)}=j := by
    rw [←{order}.order.apply_symm_apply j]
  rw [←e]
  fin_cases s
'''
    # obtain destructuring may need explicitly name equality; replaced below
    h=h.replace(f'  obtain ⟨{",".join(names)}⟩ := {order}.order.symm j\n  have e : {order}.order {tup(names)}=j := by\n    rw [←{order}.order.apply_symm_apply j]',f'  rcases eq : {order}.order.symm j with ⟨{",".join(names)}⟩\n  have e : {order}.order {tup(names)}=j := by\n    rw [←eq,{order}.order.apply_symm_apply]')
    for k in range(n-1):
        h+=f'''  · have q (p : StoredJacobian.P) (l : Fin 6) := {w}_swap{k} inputBox input_symm p l {' '.join(names)}
    have t := from_polynomial_eq inputBox .{w} _ _ q i
    simpa [step] using t
'''
    h+=f'''
theorem raw_cols_step : ∀ s : Fin {n-1}, ∀ j : Fin {width}, rawCols j=rawCols (step s j) := by decide +kernel
theorem err_cols_step : ∀ s : Fin {n-1}, ∀ j : Fin {width}, errCols j=errCols (step s j) := by decide +kernel
theorem check_step (i : Fin 30) (s : Fin {n-1}) (j : Fin {width}) :
    entryCheck i j ↔ entryCheck i (step s j) := by
  unfold entryCheck
  rw [step_box s j i,show rational rawCols i j=rational rawCols i (step s j) by
      unfold rational num; rw [raw_cols_step s j],
    show rational errCols i j=rational errCols i (step s j) by
      unfold rational num; rw [err_cols_step s j]]

def replay : List (Fin {n-1}) → Fin {width} → Fin {width}
  | [],j=>j
  | s::ss,j=>replay ss (step s j)
theorem replay_iff (i : Fin 30) (ss : List (Fin {n-1})) (j : Fin {width}) :
    entryCheck i j ↔ entryCheck i (replay ss j) := by
  induction ss generalizing j with
  | nil=>rfl
  | cons s ss ih=>exact (check_step i s j).trans (ih (step s j))
def canonicalCols : Fin {count}→Fin {width} := {vec([lookup[x]for x in canonical])}
def rank : Fin {width}→Fin {count} := {vec([rank[tuple(sorted(x))]for x in idx])}
def path : Fin {width}→List (Fin {n-1}) := {vec(["["+",".join(map(str,s))+"]"for s in paths])}
theorem canonical_run : ∀ j, replay (path j) j=canonicalCols (rank j) := by decide +kernel
theorem check_canonical (i : Fin 30) (j : Fin {width}) :
    entryCheck i j ↔ entryCheck i (canonicalCols (rank j)) := by
  rw [←canonical_run]
  exact replay_iff _ _ _
run_cmd do
  for n in [``input_symm,``step_box,``raw_cols_step,``err_cols_step,``check_canonical] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end {R}
'''
    put(kind+"Transport",R+".Transport",h,["PredictorBoxSymmetry",kind+"Check"])
    for i in range(30):
        h=header.replace(f"import {R}.Check",f"import {R}.Transport")
        h+=f"""theorem row{i:02}_canonical : ∀ j : Fin {count}, entryCheck {i} (canonicalCols j) := by decide +kernel
theorem row{i:02} (j : Fin {width}) : entryCheck {i} j :=
  (check_canonical {i} j).mpr (row{i:02}_canonical (rank j))
end {R}
"""
        put(f"{kind}Entry{i:02}",R+f".Row{i:02}",h,[kind+"Transport"])
    shutil.copyfile(source/(kind+"Physical.lean"),out/(kind+"Physical.lean"));reg[kind+"Physical"]=m[kind+"Physical"]
    (out/"manifest.json").write_text(json.dumps({"scope":"complete original ordered checks via exact adjacent swaps; no kernel claim","plan_sha256":sha(plan),"original_ordered_checks":30*width,"canonical_checks":30*count,"transported_checks":30*(width-count),"modules":reg},indent=2)+"\n")
    print(kind,"canonical",30*count,"transported",30*(width-count),"total",30*width)
if __name__=="__main__":
 p=argparse.ArgumentParser(description=__doc__);p.add_argument("kind",choices=["T3","T4"])
 for k in ("plan","source","generic","out"):p.add_argument(k,type=Path)
 a=p.parse_args();emit(a.kind,a.plan,a.source,a.generic,a.out)
