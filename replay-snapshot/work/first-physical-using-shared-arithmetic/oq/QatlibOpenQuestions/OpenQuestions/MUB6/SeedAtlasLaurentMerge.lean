module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentArithmetic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Combine already ordered Laurent rows without reducing a comparison sort in the kernel.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.Laurent.Merge

/-- Merge two coefficient rows, checking the entire frequency before adding coefficients. -/
def run : ℕ → Terms → Terms → Terms
  | 0, p, q => p++q
  | _+1, [], q => q
  | _+1, p, [] => p
  | n+1, x::xs, y::ys =>
    if x.1 = y.1 then
      let c := x.2+y.2
      if c=0 then run n xs ys else (x.1,c)::run n xs ys
    else if code x.1 < code y.1 then x::run n xs (y::ys)
    else y::run n (x::xs) ys

private theorem head_eval (χ : Character) (t : Term) (p : Terms) :
    eval χ (t::p) = (t.2:ℂ)*χ.atKey t.1 + eval χ p := by simp [eval]

private theorem run_eval (χ : Character) (n : ℕ) (p q : Terms) :
    eval χ (run n p q) = eval χ p + eval χ q := by
  induction n generalizing p q with
  | zero => simp [run,eval]
  | succ n ih =>
    cases p with
    | nil => simp [run,eval]
    | cons x xs =>
      cases q with
      | nil => simp [run,eval]
      | cons y ys =>
        rcases x with ⟨k,a⟩
        rcases y with ⟨l,b⟩
        by_cases eqn : k=l
        · subst l
          by_cases cancel : a+b=0
          · have h : (a:ℂ)+(b:ℂ)=0 := by exact_mod_cast cancel
            simp [run,cancel,ih,head_eval]
            linear_combination -(χ.atKey k)*h
          · simp [run,cancel,head_eval,ih]
            ring
        · by_cases smaller : code k < code l
          · simp [run,eqn,smaller,head_eval,ih]
            ring
          · simp [run,eqn,smaller,head_eval,ih]
            ring

def plus (p q : Terms) : Terms := run (p.length+q.length) p q

theorem plus_eval (χ : Character) (p q : Terms) :
    eval χ (plus p q) = eval χ p+eval χ q := run_eval χ _ _ _

/-- Combine adjacent pairs for a balanced sum of frequency rows. -/
def pairs : List Terms → List Terms
  | a::b::ps => plus a b :: pairs ps
  | ps => ps

private theorem pairs_eval (χ : Character) (ps : List Terms) :
    ((pairs ps).map (eval χ)).sum = (ps.map (eval χ)).sum := by
  induction ps using pairs.induct with
  | case1 a b ps ih => simp [pairs,plus_eval,ih,add_assoc]
  | case2 ps h =>
    cases ps with
    | nil => rfl
    | cons a ps =>
      cases ps with
      | nil => rfl
      | cons b ps => exact False.elim (h a b ps rfl)

def rounds : ℕ → List Terms → Terms
  | 0, ps => ps.flatten
  | n+1, ps => rounds n (pairs ps)

private theorem rounds_eval (χ : Character) (n : ℕ) (ps : List Terms) :
    eval χ (rounds n ps) = (ps.map (eval χ)).sum := by
  induction n generalizing ps with
  | zero =>
    induction ps with
    | nil => simp [rounds,eval]
    | cons p ps ih =>
      change eval χ (p ++ ps.flatten) = eval χ p + (ps.map (eval χ)).sum
      rw [show eval χ (p++ps.flatten) = eval χ p + eval χ ps.flatten by simp [eval]]
      exact congrArg (eval χ p + ·) ih
  | succ n ih => rw [rounds,ih,pairs_eval]

/-- Order a polynomial by balanced merging of single coefficients. -/
def order (p : Terms) : Terms := rounds (p.length.log2+1) (p.map fun t => [t])

theorem order_eval (χ : Character) (p : Terms) : eval χ (order p) = eval χ p := by
  rw [order,rounds_eval]
  simp [eval,List.map_map,Function.comp_def]

/-- One translated copy of the right factor for a fixed term of the left factor. -/
def row (x : Term) (q : Terms) : Terms := q.map fun t => (x.1+t.1,x.2*t.2)

/-- Balanced multiplication of sorted rows. -/
def times (p q : Terms) : Terms := rounds (p.length.log2+1) (p.map fun x => row x q)

theorem times_eval (χ : Character) (p q : Terms) : eval χ (times p q) = eval χ p*eval χ q := by
  have h : eval χ (p.map (fun x => row x q)).flatten = eval χ p*eval χ q := by
    change eval χ (p.flatMap fun x => q.map (fun y => (x.1+y.1,x.2*y.2))) = _
    exact (compact_eval χ _).symm.trans (mul_eval χ p q)
  rw [times,rounds_eval]
  exact (rounds_eval χ 0 _).symm.trans h

/-- Negating frequencies reverses their increasing order. -/
def conjugate (p : Terms) : Terms := (Laurent.conj p).reverse

theorem conjugate_eval (χ : Character) (p : Terms) : eval χ (conjugate p) = star (eval χ p) := by
  calc _ = eval χ (Laurent.conj p) := by simp [conjugate,eval]
       _ = _ := conj_eval χ p

#print axioms times_eval
run_cmd do
  for n in #[``times_eval,``order_eval,``conjugate_eval] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.Laurent.Merge
