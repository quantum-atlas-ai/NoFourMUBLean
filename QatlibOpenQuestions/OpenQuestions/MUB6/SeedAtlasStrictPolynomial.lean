module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasAffineArithmetic
public import Mathlib.Analysis.Complex.Basic

/-!
# The source real strict-seed polynomial as an arithmetic circuit
oq_supports: mub6
-/

@[expose] public section
set_option warningAsError true
set_option autoImplicit false

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Affine

inductive Expr where
  | const : ℤ → Expr
  | coord : I → Bool → Expr
  | plus : Expr → Expr → Expr
  | minus : Expr → Expr → Expr
  | neg : Expr → Expr
  | times : Expr → Expr → Expr

instance : Add Expr := ⟨Expr.plus⟩
instance : Sub Expr := ⟨Expr.minus⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : Mul Expr := ⟨Expr.times⟩

def Expr.evalWith {α : Type*} [Add α] [Sub α] [Neg α] [Mul α] (K : ℤ→α) (p : I → Bool → α) : Expr → α
  | .const z => K z
  | .coord i v => p i v
  | .plus a b => a.evalWith K p + b.evalWith K p
  | .minus a b => a.evalWith K p - b.evalWith K p
  | .neg a => -a.evalWith K p
  | .times a b => a.evalWith K p * b.evalWith K p

def Expr.onForms (p : I → Bool → Form) (e : Expr) : Form := e.evalWith Form.const p
noncomputable def Expr.onReals (p : I → Bool → ℝ) (e : Expr) : ℝ := e.evalWith (fun z => (z:ℝ)) p

theorem Expr.encloses (e : Expr) (p : I → Bool → Form) (x : I → Bool → ℝ)
    (u : I → ℝ) (hu : ∀ j, |u j|≤1) (hp : ∀ j v, (p j v).Mem u (x j v)) :
    (e.onForms p).Mem u (e.onReals x) := by
  induction e with
  | const z => exact Form.const_mem z u
  | coord j v => exact hp j v
  | plus a b ha hb => exact Form.add_mem ha hb
  | minus a b ha hb => exact Form.sub_mem ha hb
  | neg a ha => exact Form.neg_mem ha
  | times a b ha hb => exact Form.mul_mem hu ha hb

abbrev ZP (α : Type*) := α×α

def zplus {α : Type*} [Add α] (x y : ZP α) : ZP α := (x.1+y.1,x.2+y.2)
def zneg {α : Type*} [Neg α] (x : ZP α) : ZP α := (-x.1,-x.2)
def zconj {α : Type*} [Neg α] (x : ZP α) : ZP α := (x.1,-x.2)
def zmul {α : Type*} [Add α] [Sub α] [Mul α] (x y : ZP α) : ZP α :=
  (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def zsq {α : Type*} [Add α] [Mul α] (x : ZP α) : α := x.1*x.1+x.2*x.2

/-- The straight-line source polynomial, shared literally between interval and real interpretations. -/
def polynomial {α : Type*} [Add α] [Sub α] [Neg α] [Mul α] (K : ℤ→α) (p : I → ZP α) : α :=
  let one := (K 1,K 0)
  let s := zneg (zplus (zplus one (p 0)) (p 1))
  let t := zneg (zplus (zplus one (p 2)) (p 3))
  let k := zneg (zplus (zplus one (zmul (p 2) (zconj (p 0)))) (zmul (p 3) (zconj (p 1))))
  let x := zsq s
  let y := zsq t
  let z := zsq k
  let q := x+y+z
  let j := K 2*(zmul (zmul s k) (zconj t)).1
  let g := K 27-K 3*q+j
  let eta := K 9-q+j
  let chi := x*y+x*z+y*z-x*y*z-(q-K 9)*(q-K 18)+(q-K 15)*j
  K 4*g*g*eta-chi*chi

def strictExpr : Expr := polynomial Expr.const fun i => (Expr.coord i false,Expr.coord i true)

theorem strictExpr_eval {α : Type*} [Add α] [Sub α] [Neg α] [Mul α] (K : ℤ→α) (p : I → Bool → α) :
    strictExpr.evalWith K p = polynomial K (fun i => (p i false,p i true)) := rfl

theorem strictExpr_forms (p : I → Bool → Form) :
    strictExpr.onForms p = polynomial Form.const (fun i => (p i false,p i true)) :=
  strictExpr_eval Form.const p

/-- Original strictness formula on four complex seed entries. -/
noncomputable def strictR (p : I → ℂ) : ℝ :=
  let s := -(1+p 0+p 1)
  let t := -(1+p 2+p 3)
  let k := -(1+p 2*star (p 0)+p 3*star (p 1))
  let x := Complex.normSq s
  let y := Complex.normSq t
  let z := Complex.normSq k
  let q := x+y+z
  let j := 2*(s*k*star t).re
  let g := 27-3*q+j
  let eta := 9-q+j
  let chi := x*y+x*z+y*z-x*y*z-(q-9)*(q-18)+(q-15)*j
  4*g^2*eta-chi^2

noncomputable def parts (p : I → ℂ) (i : I) (imag : Bool) : ℝ := if imag then (p i).im else (p i).re

private def pairOf (z : ℂ) : ZP ℝ := (z.re,z.im)
private theorem pair_one : ((1,0) : ZP ℝ) = pairOf 1 := by simp [pairOf]
private theorem pair_add (z w : ℂ) : zplus (pairOf z) (pairOf w) = pairOf (z+w) := rfl
private theorem pair_neg (z : ℂ) : zneg (pairOf z) = pairOf (-z) := rfl
private theorem pair_conj (z : ℂ) : zconj (pairOf z) = pairOf (star z) := rfl
private theorem pair_mul (z w : ℂ) : zmul (pairOf z) (pairOf w) = pairOf (z*w) := by
  simp only [zmul,pairOf,Complex.mul_re,Complex.mul_im]
private theorem pair_sq (z : ℂ) : zsq (pairOf z) = Complex.normSq z := by simp [zsq,pairOf,Complex.normSq_apply]
private theorem pair_re (z : ℂ) : (pairOf z).1 = z.re := rfl

theorem strictExpr_real (p : I → ℂ) : strictExpr.onReals (parts p) = strictR p := by
  rw [Expr.onReals,strictExpr_eval]
  change polynomial (fun n : ℤ => (n:ℝ)) (fun i => pairOf (p i)) = _
  simp only [polynomial,Int.cast_ofNat,Int.cast_one,Int.cast_zero,pair_one,pair_add,
    pair_neg,pair_conj,pair_mul,pair_sq,pair_re,strictR,sq,mul_assoc]

end QatlibOpenQuestions.MUB6.SeedAtlas.Affine
