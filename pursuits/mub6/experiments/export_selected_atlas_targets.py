"""Emit source-exact used-cap target indices and a selected-atlas closure proof.

This proves only the finite index closure.  A physical transfer must separately
bind its original cap and original group index to the emitted tag.
"""
import argparse,hashlib,json,gzip
from pathlib import Path
from collections import Counter
from check_atlas_edge_closure import inventory,ATLAS
from check_seed_atlas_cap_rows import EXPECTED_SHA256

PREFIX="MUB6Joint.Mixed.SelectedTargets"
NS="NoFourMUBs.SeedAtlas.Mixed.Selected"
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def components(adj):
    rev=[set() for _ in adj]
    for i,ds in enumerate(adj):
        for j in ds:rev[j].add(i)
    seen=set();order=[]
    for i in range(len(adj)):
        if i in seen:continue
        seen.add(i);stack=[(i,iter(sorted(adj[i])))]
        while stack:
            k,it=stack[-1]
            try:j=next(it)
            except StopIteration:order.append(k);stack.pop();continue
            if j not in seen:seen.add(j);stack.append((j,iter(sorted(adj[j]))))
    out=[];idx={}
    for i in reversed(order):
        if i in idx:continue
        c=[];todo=[i];idx[i]=len(out)
        while todo:
            k=todo.pop();c.append(k)
            for j in sorted(rev[k]):
                if j not in idx:idx[j]=len(out);todo.append(j)
        out.append(sorted(c))
    sinks=[p for k,p in enumerate(out)if all(idx[j]==k for i in p for j in adj[i])]
    return out,sinks

def generate(atlas,screen,out):
    n,adj,counts,rows=inventory(atlas)
    report=json.loads(screen.read_text())
    digest=hashlib.sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest()
    assert digest==report["cap_target_rows_sha256"] and report["atlas_sha256"]==EXPECTED_SHA256
    omitted=report["omitted_seeds"];keep=set(range(n+1))-set(omitted)
    assert len(keep)==2758 and n in keep and all(adj[i]<=keep for i in keep)
    comps,sinks=components(adj);assert len(sinks)==1 and set(sinks[0])==keep
    out.mkdir(parents=True,exist_ok=True);jobs=[]
    def put(tag,body):
        mod=PREFIX+("."+tag if tag else "")
        f=out/Path(*mod.split(".")).with_suffix(".lean");f.parent.mkdir(parents=True,exist_ok=True);f.write_text(body)
        jobs.append(dict(module=mod,source_sha256=sha(f)))
    header=f"""set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NS}
"""
    end=f"\nend {NS}\n"
    core=f"""import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Init.Data.List.Lemmas

{header}def omitted : List Nat := [{", ".join(map(str,omitted))}]
abbrev Id := {{j : Fin 2775 // j.val ∉ omitted}}

inductive Kind where
  | T0 | T1 | T3
  deriving DecidableEq

/-- The original cap group index, transfer kind and original target number.
The geometry of the cap and the transfer inequalities are separate proofs. -/
structure CapTag where
  groupIndex : Nat
  kind : Kind
  target : Nat
  deriving DecidableEq

def CapTag.valid (c : CapTag) : Bool :=
  match c.kind with
  | .T0 => decide (c.target < 2775 ∧ c.target ∉ omitted)
  | .T1 => decide (c.target < 2775 ∧ c.target ∉ omitted)
  | .T3 => decide (c.target = 0)

/-- Every checked original target can be named in the selected finite atlas. -/
def CapTag.toIndex (c : CapTag) (h : c.valid = true) : Sum Id (Fin 1) := by
  cases c with
  | mk g kind target =>
    cases kind
    · change decide (target < 2775 ∧ target ∉ omitted) = true at h
      have ht := of_decide_eq_true h
      exact .inl ⟨⟨target,ht.1⟩,ht.2⟩
    · change decide (target < 2775 ∧ target ∉ omitted) = true at h
      have ht := of_decide_eq_true h
      exact .inl ⟨⟨target,ht.1⟩,ht.2⟩
    · exact .inr 0

def RowClosed (r : List CapTag) : Prop := r.all CapTag.valid = true
instance (r : List CapTag) : Decidable (RowClosed r) := inferInstanceAs (Decidable (r.all CapTag.valid = true))

theorem RowClosed.append {{a b : List CapTag}} (ha : RowClosed a) (hb : RowClosed b) :
    RowClosed (a++b) := by
  unfold RowClosed at *
  rw [List.all_append,ha,hb]
  rfl

theorem RowClosed.tag_valid {{r : List CapTag}} (h : RowClosed r) (i : Fin r.length) :
    (r.get i).valid = true :=
  List.all_eq_true.mp h _ (List.get_mem r i)

/-- A cap index now gives an actual selected target, without creating any
certificate for an omitted seed. -/
def RowClosed.cap_target {{r : List CapTag}} (h : RowClosed r) (i : Fin r.length) :
    Sum Id (Fin 1) := (r.get i).toIndex (h.tag_valid i)

theorem selected_count :
    ((List.range 2775).filter (fun j => !omitted.contains j)).length = 2757 := by decide +kernel

#print axioms RowClosed.tag_valid
run_cmd do
  for d in [``RowClosed.tag_valid,``CapTag.toIndex,``selected_count] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"
"""+end
    put("Core",core)
    def lit(rs):
        return "["+", ".join(f"⟨{g}, .{kind}, {k}⟩"for cap,g,kind,k in rs)+"]"
    # Each seed has at most 327 caps. Keep 16 source rows per module to
    # cap elaboration and preserve independently resumable original indices.
    chunk=16;seed_batches=[]
    for lo in range(0,n,chunk):
        hi=min(lo+chunk,n);ids=[i for i in range(lo,hi)if i in keep]
        tag=f"SeedBatch{lo:04}";seed_batches.append(tag)
        s=f"import {PREFIX}.Core\n\n"+header
        for i in ids:
            s+=f"def tags{i:04} : List CapTag := {lit(rows[i])}\ntheorem tags{i:04}_closed : RowClosed tags{i:04} := by decide +kernel\n"
        if ids:
            s+=f"def seedBatch{lo:04} : Nat → List CapTag\n"
            s+="".join(f"  | {i} => tags{i:04}\n"for i in ids)+"  | _ => []\n"
            s+=f"theorem seedBatch{lo:04}_closed (j : Nat) : RowClosed (seedBatch{lo:04} j) := by\n  unfold seedBatch{lo:04}\n  split\n"
            s+="".join(f"  · exact tags{i:04}_closed\n"for i in ids)+"  · rfl\n"
        else:
            s+=f"def seedBatch{lo:04} (_ : Nat) : List CapTag := []\ntheorem seedBatch{lo:04}_closed (j : Nat) : RowClosed (seedBatch{lo:04} j) := by rfl\n"
        put(tag,s+end)
    # Split the much larger unique Fourier edge row at exact original indices.
    edge_batches=[];edge_names=[]
    for lo in range(0,len(rows[n]),128):
        tag=f"EdgeBatch{lo:05}";edge_batches.append(tag);fn=f"edgeTags{lo:05}";edge_names.append(fn)
        rs=rows[n][lo:lo+128]
        s=f"import {PREFIX}.Core\n\n"+header+f"def {fn} : List CapTag := {lit(rs)}\ntheorem {fn}_closed : RowClosed {fn} := by decide +kernel\n"+end
        put(tag,s)
    s="".join(f"import {PREFIX}.{tag}\n"for tag in seed_batches)+header
    s+="def batchTags : Nat → Nat → List CapTag\n"
    s+="".join(f"  | {lo//chunk} => seedBatch{lo:04}\n"for lo in range(0,n,chunk))+"  | _ => fun _ => []\n"
    s+="theorem batchTags_closed (b j : Nat) : RowClosed (batchTags b j) := by\n  unfold batchTags\n  split\n"
    s+="".join(f"  · exact seedBatch{lo:04}_closed j\n"for lo in range(0,n,chunk))+"  · rfl\n"
    s+=f"""def seedTags (j : Fin 2775) : List CapTag := batchTags (j.val/{chunk}) j.val
theorem seedTags_closed (j : Id) : RowClosed (seedTags j.val) := batchTags_closed _ _
"""
    put("Seeds",s+end)
    def combine(names):
        if len(names)==1:return names[0],names[0]+"_closed"
        mid=len(names)//2;a,ha=combine(names[:mid]);b,hb=combine(names[mid:])
        return f"({a} ++ {b})",f"(RowClosed.append {ha} {hb})"
    term,proof=combine(edge_names)
    s="".join(f"import {PREFIX}.{tag}\n"for tag in edge_batches)+header
    s+=f"def edgeTags : List CapTag := {term}\ntheorem edgeTags_closed : RowClosed edgeTags := {proof}\n"
    put("Edge",s+end)
    s=f"import {PREFIX}.Seeds\nimport {PREFIX}.Edge\nimport Lean.Util.CollectAxioms\n\n"+header+"""def seedTarget (j : Id) (cap : Fin (seedTags j.val).length) : Sum Id (Fin 1) :=
  (seedTags_closed j).cap_target cap
def edgeTarget (cap : Fin edgeTags.length) : Sum Id (Fin 1) :=
  edgeTags_closed.cap_target cap
#print axioms seedTags_closed
#print axioms edgeTags_closed
run_cmd do
  for d in [``seedTags_closed,``edgeTags_closed,``seedTarget,``edgeTarget] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
"""+end
    put("",s)
    m=dict(scope="source index closure only; no physical cap or local exclusion proof",atlas_sha256=sha(atlas),cap_target_rows_sha256=digest,screen_sha256=sha(screen),omitted=omitted,selected_seed_count=len(keep)-1,kept_cap_count=sum(len(rows[i])for i in keep),scc_sizes=sorted(map(len,comps),reverse=True),sink_sizes=[len(x)for x in sinks],sink_includes_edge=[n in x for x in sinks],modules=jobs)
    (out/"manifest.json").write_text(json.dumps(m,indent=2)+"\n")
    return m
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("output",type=Path);p.add_argument("--atlas",type=Path,default=ATLAS);p.add_argument("--screen",type=Path,required=True)
    a=p.parse_args();m=generate(a.atlas,a.screen,a.output);print(m["selected_seed_count"],m["kept_cap_count"],len(m["modules"]),"candidate modules")
