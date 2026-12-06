"""Compress exact raw fourth-coefficient checking to the 35 sorted tuples.

No physical coefficient is discarded: a generic polynomial equality transports
all 256 ordered coordinates, and each literal rounded/error table is checked
against its own sorted representative.  The generated Lean is a candidate.
"""
import argparse,hashlib,itertools,json
from pathlib import Path

PREFIX="QatlibOpenQuestions.OpenQuestions.MUB6."
ROOT="QatlibOpenQuestions.MUB6.SeedAtlas."

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def generate(seed,data,out,split_hsym=False):
    assert seed>=0
    tuples=list(itertools.product(range(4),repeat=4));ix={q:i for i,q in enumerate(tuples)}
    reps=sorted(set(tuple(sorted(q))for q in tuples));assert len(reps)==35
    repidx={q:i for i,q in enumerate(reps)}
    representatives="!["+",".join(str(ix[q])for q in reps)+"]"
    mapping="!["+",".join(str(repidx[tuple(sorted(q))])for q in tuples)+"]"
    out.mkdir(parents=True,exist_ok=True);jobs=[]
    def put(tag,text):
        f=out/(tag+".lean");f.write_text(text);jobs.append(dict(module=PREFIX+tag,source_sha256=sha(f)))
    generic=f"""module
public import {PREFIX}SeedAtlasQuarticDirections
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ROOT}FourthSymmetry
open QuarticDirections (order)

abbrev Quad := Fin 4 × (Fin 4 × (Fin 4 × Fin 4))
def coeff (D : ℤ) (u : Fin 4 → ℤ) (h : Fin 4 → Fin 4 → ℤ) (q : Quad) : ℤ × ℤ :=
  let a := q.1
  let b := q.2.1
  let c := q.2.2.1
  let d := q.2.2.2
  ⟨-(u a*u b*u c*u d) + D^2*(h a b*h c d+h a c*h b d+h a d*h b c),
   -(D*(h a b*u c*u d+h a c*u b*u d+h a d*u b*u c+
          h b c*u a*u d+h b d*u a*u c+h c d*u a*u b))⟩

private theorem swap01 (D : ℤ) (u : Fin 4 → ℤ) (h : Fin 4 → Fin 4 → ℤ)
    (hs : ∀ a b, h a b=h b a) (a b c d : Fin 4) :
    coeff D u h (b,(a,(c,d)))=coeff D u h (a,(b,(c,d))) := by
  apply Prod.ext
  · simp only [coeff,hs b a]; ring
  · simp only [coeff,hs b a]; ring

private theorem swap12 (D : ℤ) (u : Fin 4 → ℤ) (h : Fin 4 → Fin 4 → ℤ)
    (hs : ∀ a b, h a b=h b a) (a b c d : Fin 4) :
    coeff D u h (a,(c,(b,d)))=coeff D u h (a,(b,(c,d))) := by
  apply Prod.ext
  · simp only [coeff,hs c b]; ring
  · simp only [coeff,hs c b]; ring

private theorem swap23 (D : ℤ) (u : Fin 4 → ℤ) (h : Fin 4 → Fin 4 → ℤ)
    (hs : ∀ a b, h a b=h b a) (a b c d : Fin 4) :
    coeff D u h (a,(b,(d,c)))=coeff D u h (a,(b,(c,d))) := by
  apply Prod.ext
  · simp only [coeff,hs d c]; ring
  · simp only [coeff,hs d c]; ring

def step01 : Quad → Quad
  | (a,(b,(c,d))) => if a≤b then (a,(b,(c,d))) else (b,(a,(c,d)))
def step12 : Quad → Quad
  | (a,(b,(c,d))) => if b≤c then (a,(b,(c,d))) else (a,(c,(b,d)))
def step23 : Quad → Quad
  | (a,(b,(c,d))) => if c≤d then (a,(b,(c,d))) else (a,(b,(d,c)))

def sort (q : Quad) : Quad := step01 (step12 (step01 (step23 (step12 (step01 q)))))

private theorem step01_eq (D : ℤ) (u : Fin 4 → ℤ) (h : Fin 4 → Fin 4 → ℤ)
    (hs : ∀ a b, h a b=h b a) (q : Quad) : coeff D u h (step01 q)=coeff D u h q := by
  rcases q with ⟨a,b,c,d⟩
  change coeff D u h (if a≤b then (a,(b,(c,d))) else (b,(a,(c,d))))=coeff D u h (a,(b,(c,d)))
  split
  · rfl
  · exact swap01 D u h hs a b c d
private theorem step12_eq (D : ℤ) (u : Fin 4 → ℤ) (h : Fin 4 → Fin 4 → ℤ)
    (hs : ∀ a b, h a b=h b a) (q : Quad) : coeff D u h (step12 q)=coeff D u h q := by
  rcases q with ⟨a,b,c,d⟩
  change coeff D u h (if b≤c then (a,(b,(c,d))) else (a,(c,(b,d))))=coeff D u h (a,(b,(c,d)))
  split
  · rfl
  · exact swap12 D u h hs a b c d
private theorem step23_eq (D : ℤ) (u : Fin 4 → ℤ) (h : Fin 4 → Fin 4 → ℤ)
    (hs : ∀ a b, h a b=h b a) (q : Quad) : coeff D u h (step23 q)=coeff D u h q := by
  rcases q with ⟨a,b,c,d⟩
  change coeff D u h (if c≤d then (a,(b,(c,d))) else (a,(b,(d,c))))=coeff D u h (a,(b,(c,d)))
  split
  · rfl
  · exact swap23 D u h hs a b c d

theorem sort_eq (D : ℤ) (u : Fin 4 → ℤ) (h : Fin 4 → Fin 4 → ℤ)
    (hs : ∀ a b, h a b=h b a) (q : Quad) : coeff D u h (sort q)=coeff D u h q := by
  simp only [sort, step01_eq D u h hs, step12_eq D u h hs, step23_eq D u h hs]

def canonical (j : Fin 256) : Fin 256 := order (sort (order.symm j))
def rep : Fin 35 → Fin 256 := {representatives}
def repIndex : Fin 256 → Fin 35 := {mapping}
theorem rep_cover : ∀ j, rep (repIndex j)=canonical j := by decide +kernel

theorem canonical_coeff (D : ℤ) (u : Fin 4 → ℤ) (h : Fin 4 → Fin 4 → ℤ)
    (hs : ∀ a b, h a b=h b a) (j : Fin 256) :
    coeff D u h (order.symm (canonical j))=coeff D u h (order.symm j) := by
  rw [canonical,Equiv.symm_apply_apply,sort_eq D u h hs]

#print axioms canonical_coeff
run_cmd do
  for d in [``canonical_coeff,``rep_cover] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end {ROOT}FourthSymmetry
"""
    put("SeedAtlasFourthSymmetry",generic)
    ns=f"{ROOT}FirstHessian.Seed{seed}.RawFourth"
    stem=f"SeedAtlasSeed{seed:04}RawFourth"
    bridge=f"""module
public import {PREFIX}SeedAtlasFourthSymmetry
public import {PREFIX}{stem}Data
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}
open NormalGram (K)
open NormalBasis (Cell)
open FirstHessian.Seed{seed}
open FourthSymmetry (canonical rep repIndex rep_cover)

private theorem hNum_sym : ∀ (p : Cell) (a b : Fin 4),
    hNum p (pair a b)=hNum p (pair b a) := by decide +kernel

private theorem hDiff_sym (i : K) (k : Fin 6) (a b : Fin 4) :
    hDiff i k (pair a b)=hDiff i k (pair b a) := by
  unfold hDiff
  rw [hNum_sym _ a b,hNum_sym _ a b]

theorem coefficient_sym (i : K) (k : Fin 6) (j : Fin 256) :
    mixedNum i k (canonical j)=mixedNum i k j ∧ pureNum i k (canonical j)=pureNum i k j := by
  have e := FourthSymmetry.canonical_coeff uDen (uDiff i k)
    (fun a b => hDiff i k (pair a b)) (hDiff_sym i k) j
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem mid_sym (i : K) (j : Fin 256) : midNum i (canonical j)=midNum i j := by
  unfold midNum
  apply Finset.sum_congr rfl
  intro k _
  rw [(coefficient_sym i k j).1,(coefficient_sym i k j).2]

theorem rad_sym (i : K) (j : Fin 256) : radNum i (canonical j)=radNum i j := by
  unfold radNum
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [(coefficient_sym i k j).1,(coefficient_sym i k j).2]

/-- The same 256 ordered checks follow from exact literal symmetry, the
35 representatives, and the generic algebraic coefficient invariance. -/
theorem checked_of_rep (i : K)
    (hE : ∀ j, errorNum i j=errorNum i (canonical j))
    (hR : ∀ j, rounded i j=rounded i (canonical j))
    (h : ∀ k : Fin 35, errCheck i (rep k)=true) :
    ∀ j : Fin 256, errCheck i j=true := by
  intro j
  have q := h (repIndex j)
  rw [rep_cover] at q
  unfold errCheck at q ⊢
  rw [hE j,hR j,←mid_sym i j,←rad_sym i j]
  exact q
#print axioms checked_of_rep
run_cmd do
  for ax in ← Lean.collectAxioms ``checked_of_rep do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end {ns}
"""
    if split_hsym:
        # The stored normal Hessian proposal has only 21 coefficient rows.
        # Reuse the already-checked exact source multiplication h_binding,
        # rather than normalize the entire large physical numerator table.
        hsym=f"""module
public import {PREFIX}{stem}Data
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}
open NormalGram (K N)
open NormalBasis (Cell)
open FirstHessian.Seed{seed}

private theorem hRaw_sym (a b : Fin 4) (k : N) :
    hRaw k (pair a b)=hRaw k (pair b a) := by
  revert k
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem hNum_sym (p : Cell) (a b : Fin 4) :
    hNum p (pair a b)=hNum p (pair b a) := by
  rw [h_binding p (pair a b),h_binding p (pair b a)]
  apply Finset.sum_congr rfl
  intro k _
  rw [hRaw_sym a b k]

theorem hDiff_sym (i : K) (k : Fin 6) (a b : Fin 4) :
    hDiff i k (pair a b)=hDiff i k (pair b a) := by
  unfold hDiff
  rw [hNum_sym _ a b,hNum_sym _ a b]

#print axioms hDiff_sym
run_cmd do
  for ax in ← Lean.collectAxioms ``hDiff_sym do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end {ns}
"""
        put(stem+"HessianSymmetry",hsym)
        bridge=bridge.replace(f"public import {PREFIX}{stem}Data",f"public import {PREFIX}{stem}HessianSymmetry")
        a=bridge.index("private theorem hNum_sym")
        z=bridge.index("theorem coefficient_sym",a)
        bridge=bridge[:a]+bridge[z:]
    put(stem+"Symmetry",bridge)
    # Keep the existing all_entries interface and each original row theorem.
    for lo in range(0,30,3):
        n=stem+f"Check{lo:02}"
        text=f"""module
public import {PREFIX}{stem}Symmetry
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}
open FourthSymmetry (canonical rep)
"""
        for i in range(lo,lo+3):
            text+=f"""
private theorem errSym{i:02} : ∀ j : Fin 256, errorNum {i} j=errorNum {i} (canonical j) := by decide +kernel
private theorem roundedSym{i:02} : ∀ j : Fin 256, rounded {i} j=rounded {i} (canonical j) := by decide +kernel
private theorem repChecked{i:02} : ∀ k : Fin 35, errCheck {i} (rep k)=true := by decide +kernel
theorem row{i:02} : ∀ j : Fin 256, errCheck {i} j=true :=
  checked_of_rep {i} errSym{i:02} roundedSym{i:02} repChecked{i:02}
"""
        text+=f"end {ns}\n"
        put(n,text)
    m=dict(seed=seed,scope="candidate; unchanged original 256 ordered checks",data_sha256=sha(data),representatives=35,ordered=256,modules=jobs)
    (out/"manifest.json").write_text(json.dumps(m,indent=2)+"\n")
    return m
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,required=True);p.add_argument("data",type=Path);p.add_argument("out",type=Path);p.add_argument("--split-hsym",action="store_true")
    a=p.parse_args();print(json.dumps(generate(a.seed,a.data,a.out,a.split_hsym),indent=2))
