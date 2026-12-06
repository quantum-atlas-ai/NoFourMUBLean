module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasQuarticDirections
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FourthSymmetry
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
def rep : Fin 35 → Fin 256 := ![0,1,2,3,5,6,7,10,11,15,21,22,23,26,27,31,42,43,47,63,85,86,87,90,91,95,106,107,111,127,170,171,175,191,255]
def repIndex : Fin 256 → Fin 35 := ![0,1,2,3,1,4,5,6,2,5,7,8,3,6,8,9,1,4,5,6,4,10,11,12,5,11,13,14,6,12,14,15,2,5,7,8,5,11,13,14,7,13,16,17,8,14,17,18,3,6,8,9,6,12,14,15,8,14,17,18,9,15,18,19,1,4,5,6,4,10,11,12,5,11,13,14,6,12,14,15,4,10,11,12,10,20,21,22,11,21,23,24,12,22,24,25,5,11,13,14,11,21,23,24,13,23,26,27,14,24,27,28,6,12,14,15,12,22,24,25,14,24,27,28,15,25,28,29,2,5,7,8,5,11,13,14,7,13,16,17,8,14,17,18,5,11,13,14,11,21,23,24,13,23,26,27,14,24,27,28,7,13,16,17,13,23,26,27,16,26,30,31,17,27,31,32,8,14,17,18,14,24,27,28,17,27,31,32,18,28,32,33,3,6,8,9,6,12,14,15,8,14,17,18,9,15,18,19,6,12,14,15,12,22,24,25,14,24,27,28,15,25,28,29,8,14,17,18,14,24,27,28,17,27,31,32,18,28,32,33,9,15,18,19,15,25,28,29,18,28,32,33,19,29,33,34]
theorem rep_cover : ∀ j, rep (repIndex j)=canonical j := by decide +kernel

theorem canonical_coeff (D : ℤ) (u : Fin 4 → ℤ) (h : Fin 4 → Fin 4 → ℤ)
    (hs : ∀ a b, h a b=h b a) (j : Fin 256) :
    coeff D u h (order.symm (canonical j))=coeff D u h (order.symm j) := by
  rw [canonical,Equiv.symm_apply_apply,sort_eq D u h hs]

#print axioms canonical_coeff
run_cmd do
  for d in [``canonical_coeff,``rep_cover] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FourthSymmetry
