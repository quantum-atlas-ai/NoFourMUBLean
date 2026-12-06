"""Generate a faster exact evaluator of the original Stage C joint tests.

This is a source transformation, not a verification receipt.  The generated
rfl theorems compare the complete original jointOB/jointUB expressions after
substituting their per-label data.  Numeric cache packets still need separate
kernel equality checks for every label.
"""
import argparse,hashlib,json,re
from pathlib import Path

PREFIX="NoFourMUBs.KernelAtlas.CachedJoint"

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def generate(original,out):
    s=original.read_text()
    lab=s[s.index("section lab")+len("section lab"):s.index("end lab")]
    pair=s[s.index("section pair")+len("section pair"):s.index("end pair")]
    # Only hoist computations that are independent of the pair multiplier.
    lab=lab.replace("(acc : V12) (row : Rows)","(d : LabelData)")
    for a,b in [
        ("SqN c acc","d.sq"),("NN c acc","d.n"),("JtZ c acc row","d.j"),
        ("RtZ c acc row","d.r"),("BtZ c t acc row","d.b"),
        ("lGJ c acc row","lGJ d"),("lGR c acc row","lGR d"),
        ("jSp c t acc","jSp t d"),("lNX c acc row","lNX d"),("lGX c acc row","lGX d"),
        ("lSX c t acc","lSX t d"),("lSY1 c t acc","lSY1 t d"),("lSYinf c t acc","lSYinf t d"),
        ("(k : ℕ) : ZP","(k : Fin 4) : ZP"),
    ]:lab=lab.replace(a,b)
    assert not any(x in lab for x in ("acc","row","JtZ","SqN"))
    pair=pair.replace("(A B : Lab) (h : ℕ)","(A B : Lab) (a b : LabelData) (h : ℕ)")
    pair=pair.replace("def lEB (L : Lab) (y", "def lEB (L : Lab) (d : LabelData) (y")
    for target,d in [("L","d"),("A","a"),("B","b")]:
        for f in ("lNX","lGX","lGJ","lGR"):
            pair=pair.replace(f"{f} c (lacc tb c {target}) (lrow tb c {target})",f"{f} {d}")
        for f in ("lSX","lSY1","lSYinf"):
            pair=pair.replace(f"{f} c t (lacc tb c {target})",f"{f} t {d}")
        pair=pair.replace(f"lBk c t (lacc tb c {target}) (lrow tb c {target})",f"lBk {d}")
        pair=pair.replace(f"lOK c t (lacc tb c {target}) (lrow tb c {target})",f"lOK t {d}")
        pair=pair.replace(f"lC c (lacc tb c {target})",f"lC c {d}")
        pair=pair.replace(f"labNodesB tb c {target}",f"{d}.nodes")
        pair=pair.replace(f"lEB tb c pq t tq {target}",f"lEB c pq t tq {target} {d}")
    for old,new in [
        ("jGJA tb c A h","jGJA a h"),("jGJB tb c B h","jGJB b h"),
        ("jUX tb c t A B h","jUX a b h"),("jCommon tb c t A B h","jCommon t a b h"),
        ("jVXA tb c A h","jVXA a h"),("jVXB tb c B h","jVXB b h"),
        ("jRhs tb c pq t tq A B h","jRhs c pq t tq A B a b h"),
    ]:pair=pair.replace(old,new)
    assert "lacc" not in pair and "lrow" not in pair and "labNodesB" not in pair
    # A fixed finite label table can be checked by plain DecidableEq on lists,
    # avoiding repeated evaluation of all J/R/B entry functions on every pair.
    h=f"""import KernelAtlas.X.SC175.UpperPairs.IndependentRows
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped BigOperators
noncomputable section
namespace {PREFIX}
open NoFourMUBs.KernelAtlas
local notation "I6" => Sum (Fin 3) (Fin 3)

structure LabelData where
  nodes : Bool
  n : I6 → Nat
  sq : I6 → Nat
  j : I6 → I6 → ZP
  r : I6 → I6 → ZP
  b : I6 → Fin 4 → ZP

def labelData (tb : Tab) (c : Cfg) (t : T2Cfg) (L : Lab) : LabelData :=
  ⟨labNodesB tb c L, NN c (lacc tb c L), SqN c (lacc tb c L),
    JtZ c (lacc tb c L) (lrow tb c L), RtZ c (lacc tb c L) (lrow tb c L),
    fun i k => BtZ c t (lacc tb c L) (lrow tb c L) i k⟩

structure Packed where
  nodes : Bool
  n : List Nat
  sq : List Nat
  j : List (List ZP)
  r : List (List ZP)
  b : List (List ZP)
  deriving DecidableEq

def six {{α : Type}} (f : I6 → α) : List α :=
  [f (.inl 0), f (.inl 1), f (.inl 2), f (.inr 0), f (.inr 1), f (.inr 2)]

def four {{α : Type}} (f : Fin 4 → α) : List α := [f 0,f 1,f 2,f 3]

def pack (d : LabelData) : Packed :=
  ⟨d.nodes,six d.n,six d.sq,six (fun i => six (d.j i)),
    six (fun i => six (d.r i)), six (fun i => four (d.b i))⟩

def unpack (d : Packed) : LabelData :=
  ⟨d.nodes,fun i => d.n.getD (idx i) 0,fun i => d.sq.getD (idx i) 0,
    fun i j => (d.j.getD (idx i) []).getD (idx j) (0,0),
    fun i j => (d.r.getD (idx i) []).getD (idx j) (0,0),
    fun i k => (d.b.getD (idx i) []).getD k (0,0)⟩

private theorem six_get {{α : Type}} (f : I6 → α) (i : I6) (default : α) :
    (six f).getD (idx i) default = f i := by
  rcases i with i|i
  · refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun l => Fin.elim0 l) k
        rfl
  · refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun l => Fin.elim0 l) k
        rfl

private theorem four_get {{α : Type}} (f : Fin 4 → α) (i : Fin 4) (default : α) :
    (four f).getD i default = f i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · refine Fin.cases ?_ (fun l => ?_) k
      · rfl
      · refine Fin.cases ?_ (fun m => Fin.elim0 m) l
        rfl

theorem unpack_pack (d : LabelData) : unpack (pack d) = d := by
  cases d
  simp only [unpack,pack,six_get,four_get]

section label
{lab}
end label
section physicalPair
{pair}
end physicalPair

/-- Both cached checks are definitionally the original exact tests when the
cache is populated from the original label expressions. -/
theorem jointO_eq (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ) (A B : Lab) (h : Nat) :
    jointOB tb c pq t tq A B (labelData tb c t A) (labelData tb c t B) h =
      NoFourMUBs.KernelAtlas.jointOB tb c pq t tq A B h := by rfl

theorem jointU_eq (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ) (A B : Lab) (h : Nat) :
    jointUB tb c pq t tq A B (labelData tb c t A) (labelData tb c t B) h =
      NoFourMUBs.KernelAtlas.jointUB tb c pq t tq A B h := by rfl

def rowDecision (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ)
    (labs : List Lab) (data : Nat → Packed) (keepO keepU i j o u : Nat) : Bool :=
  let A := labs.getD i labD
  let B := labs.getD j labD
  let a := unpack (data i)
  let b := unpack (data j)
  ((keepO.testBit j || edgeOB tb pq A B || jointOB tb c pq t tq A B a b o) &&
   (keepU.testBit j || edgeUB tb pq A B || jointUB tb c pq t tq A B a b u))

theorem rowDecision_eq (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ)
    (labs : List Lab) (data : Nat → Packed) (keepO keepU i j o u : Nat)
    (hi : data i = pack (labelData tb c t (labs.getD i labD)))
    (hj : data j = pack (labelData tb c t (labs.getD j labD))) :
    rowDecision tb c pq t tq labs data keepO keepU i j o u =
      NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.rowDecision tb c pq t tq labs keepO keepU i j o u := by
  simp only [rowDecision,hi,hj,unpack_pack,jointO_eq,jointU_eq,
    NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.rowDecision]

#print axioms rowDecision_eq
run_cmd do
  for d in [``unpack_pack,``jointO_eq,``jointU_eq,``rowDecision_eq] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"
end {PREFIX}
"""
    out.parent.mkdir(parents=True,exist_ok=True);out.write_text(h)
    return dict(original_sha256=sha(original),generated_sha256=sha(out),scope="candidate; prove equality before reuse")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("original",type=Path);p.add_argument("out",type=Path)
    a=p.parse_args();print(json.dumps(generate(a.original,a.out),indent=2))
