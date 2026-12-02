module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-! Sound sparse integer Laurent arithmetic for the four phases in a seed.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.Laurent

abbrev Key := ℤ × ℤ × ℤ × ℤ
abbrev Term := Key × ℤ
abbrev Terms := List Term

/-- Character identities used to evaluate products and complex conjugates of four phase variables. -/
structure Character where
  atKey : Key → ℂ
  zeroKey : atKey 0 = 1
  sumKey : ∀ a b, atKey (a+b) = atKey a * atKey b
  negKey : ∀ a, atKey (-a) = star (atKey a)

/-- Value of a Laurent polynomial as a finite sum of complex characters. -/
noncomputable def eval (χ : Character) (p : Terms) : ℂ := (p.map fun t => (t.2 : ℂ) * χ.atKey t.1).sum

private theorem cons_eval (χ : Character) (t : Term) (ts : Terms) :
    eval χ (t::ts) = (t.2:ℂ)*χ.atKey t.1 + eval χ ts := by simp [eval]

private theorem app_eval (χ : Character) (p q : Terms) : eval χ (p++q) = eval χ p + eval χ q := by
  simp [eval]

def code (n : Key) : ℤ := n.1 + 9*(n.2.1 + 9*(n.2.2.1 + 9*n.2.2.2))

/-- Combine adjacent equal frequencies and discard a coefficient if its sum is zero. -/
def combine (x : Term) : Terms → Terms
  | [] => if x.2 = 0 then [] else [x]
  | y::ys => if x.1 = y.1 then
      if x.2 + y.2 = 0 then ys else (x.1, x.2 + y.2)::ys
    else if x.2 = 0 then y::ys else x::y::ys

private theorem combine_eval (χ : Character) (x : Term) (s : Terms) :
    eval χ (combine x s) = (x.2:ℂ)*χ.atKey x.1 + eval χ s := by
  rcases x with ⟨k,a⟩
  cases s with
  | nil =>
    by_cases ha : a = 0 <;> simp [combine,ha,eval]
  | cons y ys =>
    rcases y with ⟨l,b⟩
    by_cases hk : k = l
    · subst l
      by_cases h : a+b=0
      · have hb : (a : ℂ)+(b : ℂ)=0 := by exact_mod_cast h
        simp [combine,h,cons_eval]
        linear_combination -(χ.atKey k)*hb
      · simp [combine,h,cons_eval,Int.cast_add,add_mul,add_assoc]
    · by_cases ha : a=0 <;> simp [combine,hk,ha,cons_eval]

/-- Normalize by sorting and collecting coefficients. Equality is always checked on the full frequency. -/
def compact (p : Terms) : Terms := (p.mergeSort fun a b => decide (code a.1 ≤ code b.1)).foldr combine []

theorem compact_eval (χ : Character) (p : Terms) : eval χ (compact p) = eval χ p := by
  have fold (s : Terms) : eval χ (s.foldr combine []) = eval χ s := by
    induction s with
    | nil => rfl
    | cons a s ih => simp only [List.foldr_cons,combine_eval,ih,cons_eval]
  unfold compact
  rw [fold]
  exact ((List.mergeSort_perm _ _).map fun t : Term => (t.2:ℂ)*χ.atKey t.1).sum_eq

def plus (p q : Terms) : Terms := compact (p++q)
def neg (p : Terms) : Terms := p.map fun t => (t.1,-t.2)
def minus (p q : Terms) : Terms := plus p (neg q)
def conj (p : Terms) : Terms := p.map fun t => (-t.1,t.2)
def mul (p q : Terms) : Terms := compact (p.flatMap fun t => q.map fun u => (t.1+u.1,t.2*u.2))
def constant (z : ℤ) : Terms := [(0,z)]

theorem plus_eval (χ : Character) (p q : Terms) : eval χ (plus p q) = eval χ p + eval χ q :=
  (compact_eval χ _).trans (app_eval χ _ _)

theorem neg_eval (χ : Character) (p : Terms) : eval χ (neg p) = -eval χ p := by
  induction p with
  | nil => simp [neg,eval]
  | cons t s ih =>
    change eval χ ((t.1,-t.2)::neg s) = -eval χ (t::s)
    simp only [cons_eval,Int.cast_neg,neg_mul,ih,neg_add]

theorem minus_eval (χ : Character) (p q : Terms) : eval χ (minus p q) = eval χ p-eval χ q := by
  rw [minus,plus_eval,neg_eval,sub_eq_add_neg]

theorem conj_eval (χ : Character) (p : Terms) : eval χ (conj p) = star (eval χ p) := by
  induction p with
  | nil => simp [conj,eval]
  | cons t s ih =>
    change eval χ ((-t.1,t.2)::conj s) = star (eval χ (t::s))
    simp [cons_eval,χ.negKey,ih]

theorem mul_eval (χ : Character) (p q : Terms) : eval χ (mul p q) = eval χ p*eval χ q := by
  let row := fun (t : Term) (s : Terms) => s.map fun u => (t.1+u.1,t.2*u.2)
  have row_ok (t : Term) (s : Terms) : eval χ (row t s) = (t.2:ℂ)*χ.atKey t.1*eval χ s := by
    induction s with
    | nil => simp [row,eval]
    | cons u s ih =>
      change eval χ ((t.1+u.1,t.2*u.2)::row t s) = _
      rw [cons_eval,cons_eval,ih,χ.sumKey,Int.cast_mul]
      ring
  unfold mul
  rw [compact_eval]
  change eval χ (p.flatMap fun t => row t q) = _
  induction p with
  | nil => simp [eval]
  | cons t p ih =>
    rw [List.flatMap_cons,app_eval,row_ok,ih,cons_eval,add_mul]

theorem constant_eval (χ : Character) (z : ℤ) : eval χ (constant z) = (z:ℂ) := by
  simp [constant,eval,χ.zeroKey]

run_cmd do
  for n in #[``compact_eval,``mul_eval,``conj_eval] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.Laurent
