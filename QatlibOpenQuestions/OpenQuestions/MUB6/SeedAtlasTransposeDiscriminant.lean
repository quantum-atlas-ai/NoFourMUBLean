module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPublishedSideRoot
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStrictPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Horizontal and vertical Gram discriminants agree for each four-phase seed
oq_supports: mub6
-/

@[expose] public section

open ComplexConjugate
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SignatureContinuation

def sH (a b : ℂ) := -(1+a+b)
def rH (a b c d : ℂ) := -(1+c*conj a+d*conj b)
def swapSeed {α : Type*} (p : Fin 4→α) := ![p 0,p 2,p 1,p 3]

def den (a b c d : ℂ) := a*b*c*d
def xnum (a b c d : ℂ) := (1+a+b)*(a*b+a+b)*c*d
def ynum (a b c d : ℂ) := (1+c+d)*(c*d+c+d)*a*b
def znum (a b c d : ℂ) := (a*b+b*c+a*d)*(c*d+a*d+b*c)
def jnum (a b c d : ℂ) :=
  -((1+a+b)*(a*b+b*c+a*d)*(c*d+c+d)+(a*b+a+b)*(c*d+a*d+b*c)*(1+c+d))

def forms (D x y z J : ℂ) : Fin 3→ℂ :=
  let q := x+y+z
  ![27*D-3*q+J,9*D-q+J,
    (x*y+x*z+y*z)*D-x*y*z-(q-9*D)*(q-18*D)*D+(q-15*D)*J*D]

def cleared (a b c d : ℂ) :=
  forms (den a b c d) (xnum a b c d) (ynum a b c d) (znum a b c d) (jnum a b c d)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 5000000 in
theorem transpose_cleared (a b c d : ℂ) : cleared a b c d = cleared a c b d := by
  funext k
  fin_cases k <;> simp [cleared,forms,den,xnum,ynum,znum,jnum] <;> ring


open PublishedSide

def atoms (s t r : ℂ) : Fin 3→ℝ := ![gS s t r,etaS s t r,chiS s t r]
def factor (D : ℂ) (i : Fin 3) : ℂ := if i=2 then D^3 else D

private theorem normal_forms (D s t r : ℂ) :
    forms D (D*(Complex.normSq s:ℂ)) (D*(Complex.normSq t:ℂ)) (D*(Complex.normSq r:ℂ))
      (D*(jS s t r:ℂ)) = fun i => factor D i*(atoms s t r i:ℂ) := by
  funext i
  fin_cases i <;> simp [forms,factor,atoms,gS,etaS,chiS,jS,pS] <;> ring

private theorem normalized (a b c d : ℂ)
    (ha : Complex.normSq a=1) (hb : Complex.normSq b=1)
    (hc : Complex.normSq c=1) (hd : Complex.normSq d=1) :
    cleared a b c d=fun i => factor (den a b c d) i*(atoms (sH a b) (sH c d) (rH a b c d) i:ℂ) := by
  have na:=ne_zero_of_normSq ha; have nb:=ne_zero_of_normSq hb
  have nc:=ne_zero_of_normSq hc; have nd:=ne_zero_of_normSq hd
  have ca:=conj_eq_inv ha; have cb:=conj_eq_inv hb; have cc:=conj_eq_inv hc; have cd:=conj_eq_inv hd
  have sa : conj (sH a b) = -(1+a⁻¹+b⁻¹) := by simp [sH,ca,cb]
  have st : conj (sH c d) = -(1+c⁻¹+d⁻¹) := by simp [sH,cc,cd]
  have sr : conj (rH a b c d) = -(1+c⁻¹*a+d⁻¹*b) := by simp [rH,cc,cd,map_mul]
  have xr : xnum a b c d=den a b c d*(Complex.normSq (sH a b):ℂ) := by
    rw [cast_normSq',sa]
    simp only [xnum,den,sH]
    field_simp
    ring
  have yr : ynum a b c d=den a b c d*(Complex.normSq (sH c d):ℂ) := by
    rw [cast_normSq',st]
    simp only [ynum,den,sH]
    field_simp
    ring
  have zr : znum a b c d=den a b c d*(Complex.normSq (rH a b c d):ℂ) := by
    rw [cast_normSq',sr]
    simp only [znum,den,rH,ca,cb]
    field_simp
  have jr : jnum a b c d=den a b c d*(jS (sH a b) (sH c d) (rH a b c d):ℂ) := by
    rw [cast_jS,sa,st,sr]
    simp only [jnum,den,sH,rH,ca,cb]
    field_simp
    ring
  rw [cleared,xr,yr,zr,jr,normal_forms]

theorem transpose_atoms (a b c d : ℂ)
    (ha : Complex.normSq a=1) (hb : Complex.normSq b=1)
    (hc : Complex.normSq c=1) (hd : Complex.normSq d=1) :
    atoms (sH a b) (sH c d) (rH a b c d) = atoms (sH a c) (sH b d) (rH a c b d) := by
  have h:=transpose_cleared a b c d
  rw [normalized _ _ _ _ ha hb hc hd,normalized _ _ _ _ ha hc hb hd] at h
  rw [show den a c b d=den a b c d by unfold den; ring] at h
  have nz : den a b c d≠0 := by
    unfold den
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_zero_of_normSq ha) (ne_zero_of_normSq hb))
      (ne_zero_of_normSq hc)) (ne_zero_of_normSq hd)
  funext i
  have fn : factor (den a b c d) i ≠0 := by by_cases eq : i=2 <;> simp [factor,eq,nz]
  have e := mul_left_cancel₀ fn (congrFun h i)
  exact_mod_cast e

def rawR (s t r : ℂ) : ℝ :=
  let x := Complex.normSq s
  let y := Complex.normSq t
  let z := Complex.normSq r
  let q := x+y+z
  let j := 2*(s*r*conj t).re
  let g := 27-3*q+j
  let eta := 9-q+j
  let chi := x*y+x*z+y*z-x*y*z-(q-9)*(q-18)+(q-15)*j
  4*g^2*eta-chi^2

theorem raw_eq_published (s t r : ℂ) : rawR s t r=RS s t r := by
  have j : (s*r*conj t).re=(conj s*conj r*t).re := by
    rw [←Complex.conj_re (s*r*conj t)]
    simp [map_mul]
  simp only [rawR,RS,gS,etaS,chiS,pS,jS,j]

theorem strict_eq_side (p : Fin 4→ℂ) : Affine.strictR p=RS (sH (p 0) (p 1)) (sH (p 2) (p 3))
    (rH (p 0) (p 1) (p 2) (p 3)) := raw_eq_published _ _ _

theorem strict_transpose (p : Fin 4→ℂ) (hu : ∀i, Complex.normSq (p i)=1) :
    Affine.strictR (swapSeed p)=Affine.strictR p := by
  let s:=sH (p 0) (p 1); let t:=sH (p 2) (p 3); let r:=rH (p 0) (p 1) (p 2) (p 3)
  let v:=sH (p 0) (p 2); let w:=sH (p 1) (p 3); let q:=rH (p 0) (p 2) (p 1) (p 3)
  have a : atoms s t r=atoms v w q := transpose_atoms _ _ _ _ (hu 0) (hu 1) (hu 2) (hu 3)
  have e0 : gS s t r=gS v w q := congrFun a 0
  have e1 : etaS s t r=etaS v w q := congrFun a 1
  have e2 : chiS s t r=chiS v w q := congrFun a 2
  rw [strict_eq_side,strict_eq_side]
  change RS v w q=RS s t r
  rw [RS,RS,e0,e1,e2]

end QatlibOpenQuestions.MUB6.SeedAtlas.SignatureContinuation
