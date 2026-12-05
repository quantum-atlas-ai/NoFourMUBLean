module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

@[expose] public section
set_option warningAsError true
set_option autoImplicit false
open Matrix
namespace PublishedCubicSymbolic
abbrev Row := Fin 30
abbrev K := Fin 6
variable (rows : Fin 15 → K × K) (rowIndex : Row → Fin 15) (isImag : Row → Bool)
variable (centerRe centerIm : K → K → ℤ)
def rat (a : ℤ) : ℚ := (a:ℚ)/2^31
def point (a b : ℚ) : ℂ := ⟨a,b⟩
def centerValue (i j : K) := point (rat (centerRe i j)) (rat (centerIm i j))
variable (uDiff : Row → K → Fin 4 → ℤ) (hDiff : Row → K → Fin 16 → ℤ)
variable (uDen : ℤ)
variable (U : Row → K → Fin 4 → ℝ) (H : Row → K → Fin 16 → ℝ)
def firstIndex (j : Fin 64) : Fin 4 := ⟨j.val/16, by omega⟩
def middleIndex (j : Fin 64) : Fin 4 := ⟨j.val/4%4, Nat.mod_lt _ (by decide)⟩
def lastIndex (j : Fin 64) : Fin 4 := ⟨j.val%4, Nat.mod_lt _ (by decide)⟩
def pairIndex (a b : Fin 4) : Fin 16 := ⟨4*a.val+b.val, by omega⟩

def sourceTerm (i : Fin 30) (k : Fin 6) (j : Fin 64) : ℤ :=
  let a := firstIndex j
  let b := middleIndex j
  let c := lastIndex j
  let row := rows (rowIndex i)
  let zr := centerRe row.1 k*centerRe row.2 k + centerIm row.1 k*centerIm row.2 k
  let zi := centerIm row.1 k*centerRe row.2 k - centerRe row.1 k*centerIm row.2 k
  let rt := -(hDiff i k (pairIndex a b)*uDiff i k c + hDiff i k (pairIndex b c)*uDiff i k a +
    hDiff i k (pairIndex a c)*uDiff i k b)*uDen
  let it := -(uDiff i k a*uDiff i k b*uDiff i k c)
  if isImag i then zi*rt+zr*it else zr*rt-zi*it

noncomputable def midpointProduct (i : Fin 30) (k : Fin 6) : ℂ :=
  let p := rows (rowIndex i)
  centerValue centerRe centerIm p.1 k * star (centerValue centerRe centerIm p.2 k)

noncomputable def realColumn (i : Fin 30) (k : Fin 6) (j : Fin 64) : ℝ :=
  let a := firstIndex j
  let b := middleIndex j
  let c := lastIndex j
  let U := U i k
  let H := H i k
  let R := -(H (pairIndex a b)*U c + H (pairIndex b c)*U a + H (pairIndex a c)*U b)
  let I := -(U a*U b*U c)
  let z := midpointProduct rows rowIndex centerRe centerIm i k
  if isImag i then z.im*R+z.re*I else z.re*R-z.im*I

private theorem midpoint_parts (i : Fin 30) (k : Fin 6) :
    let row := rows (rowIndex i)
    (midpointProduct rows rowIndex centerRe centerIm i k).re =
      ((centerRe row.1 k:ℝ)*centerRe row.2 k + (centerIm row.1 k:ℝ)*centerIm row.2 k)/2^62 ∧
    (midpointProduct rows rowIndex centerRe centerIm i k).im =
      ((centerIm row.1 k:ℝ)*centerRe row.2 k - (centerRe row.1 k:ℝ)*centerIm row.2 k)/2^62 := by
  dsimp only
  simp only [midpointProduct,centerValue,point,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,rat,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
  constructor <;> ring

def rawScale : ℤ := 2^62*uDen^3

variable (first_difference : ∀ i k j, (uDiff i k j:ℝ)/(uDen:ℝ) = U i k j)
variable (hessian_difference : ∀ i k j, (hDiff i k j:ℝ)/(uDen:ℝ) = H i k j)

include first_difference hessian_difference in
set_option maxHeartbeats 1500000 in
theorem actual_column_term (nz : (uDen:ℝ) ≠ 0) (i : Fin 30) (k : Fin 6) (j : Fin 64) :
    realColumn rows rowIndex isImag centerRe centerIm U H i k j = (sourceTerm rows rowIndex isImag centerRe centerIm uDiff hDiff uDen i k j:ℝ)/(rawScale uDen:ℝ) := by
  obtain ⟨re,im⟩ := midpoint_parts rows rowIndex centerRe centerIm i k
  dsimp only [realColumn,sourceTerm]
  simp only [← first_difference,← hessian_difference,re,im,Int.cast_ite,Int.cast_mul,
    Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_pow,Int.cast_ofNat,rawScale]
  split
  all_goals field_simp


#print axioms actual_column_term
end PublishedCubicSymbolic
