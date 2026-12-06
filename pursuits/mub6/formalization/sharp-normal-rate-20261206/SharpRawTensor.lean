import MUB6Joint.FineInterval
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCubicDirections
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasQuarticDirections
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStoredJacobian
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SharpRawTensor
open StoredJacobian (P rowIndex isImag rows)
open Orientation FineInterval

/-- Ordered coefficient sets in the original certificate; no symmetry
compression or index changes are introduced. -/
inductive Kind where
  | c | d | a2 | t3 | t4
def width : Kind → ℕ
  | .c => 84 | .d => 441 | .a2 => 336 | .t3 => 64 | .t4 => 256

def orderC : Fin 4 × Fin 21 ≃ Fin 84 := finProdFinEquiv
def orderD : Fin 21 × Fin 21 ≃ Fin 441 := finProdFinEquiv
def orderA2 : Fin 4 × (Fin 4 × Fin 21) ≃ Fin 336 :=
  ((Equiv.refl (Fin 4)).prodCongr orderC).trans finProdFinEquiv
theorem c_order : ∀ a b, (orderC (a,b)).val=21*a.val+b.val := by decide +kernel
theorem d_order : ∀ a b, (orderD (a,b)).val=21*a.val+b.val := by decide +kernel
theorem a2_order : ∀ a b c, (orderA2 (a,(b,c))).val=84*a.val+21*b.val+c.val := by decide +kernel

structure Inputs (R : Type) where
  zRe : P → Fin 6 → R
  zIm : P → Fin 6 → R
  s : P → Fin 6 → Fin 4 → R
  h : P → Fin 6 → Fin 4 → Fin 4 → R
  x : P → Fin 6 → Fin 21 → R

def polynomial {R : Type} [Add R] [Sub R] [Mul R] [Neg R]
    (zero : R) (a : Inputs R) (p : P) (k : Fin 6) :
    (w : Kind) → Fin (width w) → R×R
  | .c, n =>
      let (i,j) := orderC.symm n
      (-(a.s p k i*a.x p k j),zero)
  | .d, n =>
      let (i,j) := orderD.symm n
      (-(a.x p k i*a.x p k j),zero)
  | .a2, n =>
      let (i,j,l) := orderA2.symm n
      (-(a.h p k i j*a.x p k l),-(a.s p k i*a.s p k j*a.x p k l))
  | .t3, n =>
      let (i,j,l) := CubicDirections.order.symm n
      (-(a.h p k i j*a.s p k l+a.h p k i l*a.s p k j+a.h p k j l*a.s p k i),
       -(a.s p k i*a.s p k j*a.s p k l))
  | .t4, n =>
      let (i,j,l,o) := QuarticDirections.order.symm n
      (a.s p k i*a.s p k j*a.s p k l*a.s p k o-
        (a.h p k i j*a.h p k l o+a.h p k i l*a.h p k j o+a.h p k i o*a.h p k j l),
       -(a.h p k i j*a.s p k l*a.s p k o+a.h p k i l*a.s p k j*a.s p k o+
         a.h p k i o*a.s p k j*a.s p k l+a.h p k j l*a.s p k i*a.s p k o+
         a.h p k j o*a.s p k i*a.s p k l+a.h p k l o*a.s p k i*a.s p k j))

def monomial {R : Type} [Add R] [Sub R] [Mul R] [Neg R]
    (zero : R) (a : Inputs R) (w : Kind) (i : Fin 30) (j : Fin (width w)) (k : Fin 6) : R :=
  let p := rowIndex i
  let q := polynomial zero a p k w j
  if isImag i then a.zRe p k*q.2+a.zIm p k*q.1
  else a.zRe p k*q.1-a.zIm p k*q.2

noncomputable def raw (a : Inputs ℝ) (w : Kind) : Matrix (Fin 30) (Fin (width w)) ℝ :=
  fun i j => ∑ k, monomial 0 a w i j k

def rawBox (a : Inputs RBall) (w : Kind) (i : Fin 30) (j : Fin (width w)) : RBall :=
  sumBox (fun k => monomial (scalar 0) a w i j k)

structure Encloses (a : Inputs RBall) (b : Inputs ℝ) : Prop where
  re : ∀ p k, (a.zRe p k).Mem (b.zRe p k)
  im : ∀ p k, (a.zIm p k).Mem (b.zIm p k)
  slope : ∀ p k i, (a.s p k i).Mem (b.s p k i)
  curvature : ∀ p k i j, (a.h p k i j).Mem (b.h p k i j)
  normal : ∀ p k i, (a.x p k i).Mem (b.x p k i)

theorem polynomial_mem (a : Inputs RBall) (b : Inputs ℝ) (h : Encloses a b)
    (p : P) (k : Fin 6) (w : Kind) (j : Fin (width w)) :
    ((polynomial (scalar 0) a p k w j).1).Mem ((polynomial 0 b p k w j).1) ∧
    ((polynomial (scalar 0) a p k w j).2).Mem ((polynomial 0 b p k w j).2) := by
  cases w <;> simp only [polynomial] <;> constructor
  all_goals
    repeat' first
      | apply FineInterval.mul_mem
      | apply FineInterval.add_mem
      | apply FineInterval.sub_mem
      | apply FineInterval.neg_mem
      | exact h.slope _ _ _
      | exact h.curvature _ _ _ _
      | exact h.normal _ _ _
      | simpa only [Rat.cast_zero] using (scalar_mem (0:ℚ))

theorem raw_mem (a : Inputs RBall) (b : Inputs ℝ) (h : Encloses a b)
    (w : Kind) (i : Fin 30) (j : Fin (width w)) :
    (rawBox a w i j).Mem (raw b w i j) := by
  apply FineInterval.sum_mem
  intro k
  have p := polynomial_mem a b h (rowIndex i) k w j
  cases e : isImag i
  · simp only [monomial,e,Bool.false_eq_true,ite_false]
    exact FineInterval.sub_mem (FineInterval.mul_mem (h.re _ _) p.1)
      (FineInterval.mul_mem (h.im _ _) p.2)
  · simp only [monomial,e,ite_true]
    exact FineInterval.add_mem (FineInterval.mul_mem (h.re _ _) p.2)
      (FineInterval.mul_mem (h.im _ _) p.1)

#print axioms raw_mem
run_cmd do
  for n in [``c_order,``d_order,``a2_order,``polynomial_mem,``raw_mem] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.SharpRawTensor
