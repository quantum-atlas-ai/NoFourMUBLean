module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGramContinuation
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Both published side equations from a physical six-dimensional Gram identity
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ObservedSides
open QatlibOpenQuestions.MUB6.SeedSide
open SideGram GramContinuation Neighborhood

/-- Pin the first row and column to phase zero using their actual entries. -/
noncomputable def gauge (q : Phase) : Phase :=
  fun i j => q i j - q i 0 - q 0 j + q 0 0

noncomputable def corner (q : Phase) : Fin 4 → ℝ :=
  ![gauge q 1 1, gauge q 1 2, gauge q 2 1, gauge q 2 2]

noncomputable def side (q : Phase) : Space :=
  ![gauge q 1 3, gauge q 1 4, gauge q 1 5, gauge q 2 3, gauge q 2 4, gauge q 2 5]

theorem axes (q : Phase) (i : Fin 6) :
    phaseMatrix6 (gauge q) 0 i = 1 ∧ phaseMatrix6 (gauge q) i 0 = 1 := by
  simp [phaseMatrix6,gauge,cis]

private theorem cis_add (a b : ℝ) : cis (a+b) = cis a * cis b := by
  simp [cis,add_mul,Complex.exp_add]

/-- A matrix whose first row and first column are already ones keeps all its entries. -/
theorem gauge_of_axes (q : Phase) (hr : ∀ i, phaseMatrix6 q 0 i = 1)
    (hc : ∀ i, phaseMatrix6 q i 0 = 1) : phaseMatrix6 (gauge q) = phaseMatrix6 q := by
  ext i j : 1
  change cis (q i j - q i 0 - q 0 j + q 0 0) = cis (q i j)
  rw [cis_add,←cis_diff,←cis_diff]
  change cis (q i j) * star (phaseMatrix6 q i 0) * star (phaseMatrix6 q 0 j) * phaseMatrix6 q 0 0 = _
  simp [hr,hc]

/-- Unit row and column multipliers in the release's direction: the original
entry is a row phase times its dephased entry times a column phase. -/
theorem row_column_witness (q : Phase) :
    ∃ r c : Fin 6 → ℂ, (∀ i, Complex.normSq (r i)=1) ∧ (∀ j, Complex.normSq (c j)=1) ∧
      ∀ i j, phaseMatrix6 q i j = r i * phaseMatrix6 (gauge q) i j * c j := by
  refine ⟨fun i => cis (q i 0),fun j => cis (q 0 j-q 0 0),?_,?_,?_⟩
  · intro i
    simp [cis,Complex.normSq_eq_norm_sq,Complex.norm_exp]
  · intro j
    simp [cis,Complex.normSq_eq_norm_sq,Complex.norm_exp]
  · intro i j
    change cis (q i j) = cis (q i 0)*cis (gauge q i j)*cis (q 0 j-q 0 0)
    rw [←cis_add,←cis_add]
    congr 1
    unfold gauge
    ring

theorem gauge_gram (q : Phase) (h : gram q = (6 : ℂ) • (1 : CM)) :
    gram (gauge q) = (6 : ℂ) • (1 : CM) := by
  ext i j : 1
  have factor : gram (gauge q) i j = cis (q j 0-q i 0) * gram q i j := by
    rw [GramContinuation.gram_entry,GramContinuation.gram_entry,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [←cis_add]
    congr 1
    unfold gauge
    ring
  rw [factor,h]
  by_cases ij : i=j
  · subst j
    simp [cis]
  · simp [Matrix.smul_apply,ij]

theorem transpose_gram (q : Phase) (h : gram q = (6 : ℂ) • (1 : CM)) :
    gram qᵀ = (6 : ℂ) • (1 : CM) := by
  let H := phaseMatrix6 q
  have r : H*((6⁻¹:ℂ) • Hᴴ)=1 := by
    rw [Matrix.mul_smul,show H*Hᴴ = (6:ℂ) • 1 from h,smul_smul]
    norm_num
  have l := mul_eq_one_comm.mp r
  rw [Matrix.smul_mul] at l
  have column : Hᴴ*H = (6:ℂ) • (1 : CM) := calc
    Hᴴ*H = (6:ℂ) • ((6⁻¹:ℂ) • (Hᴴ*H)) := by rw [smul_smul]; norm_num
    _ = _ := by rw [l]
  have tr : gram qᵀ = (Hᴴ*H)ᵀ := by
    ext i j : 1
    simp [H,gram,phaseMatrix6,Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm]
  rw [tr,column]
  simp

def front (i : Fin 3) : Fin 6 := Fin.castAdd 3 i
def back (i : Fin 3) : Fin 6 := Fin.natAdd 3 i

theorem seed_block (q : Phase) (t : Fin 4 → ℝ) (s : ∀ i, cis (t i) = cis (corner q i)) :
    E t = (phaseMatrix6 (gauge q)).submatrix front front := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    first | exact s 0 | exact s 1 | exact s 2 | exact s 3 |
      simp [E,phaseMatrix,seedPhases,phaseMatrix6,gauge,front,Fin.castAdd,cis]

theorem side_block (q : Phase) :
    B (side q) = (phaseMatrix6 (gauge q)).submatrix front back := by
  rw [side_as_phases]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> first | rfl |
    simp [phaseMatrix,sidePhases,phaseMatrix6,gauge,front,back,Fin.castAdd,Fin.natAdd,cis]

/-- These are two actual submatrices of the normalized full matrix. -/
noncomputable def upperRight (q : Phase) : M3 := (phaseMatrix6 (gauge q)).submatrix front back
noncomputable def lowerLeft (q : Phase) : M3 := (phaseMatrix6 (gauge q)).submatrix back front

theorem upperRight_eq (q : Phase) : upperRight q = B (side q) := (side_block q).symm

theorem gauge_transpose (q : Phase) : gauge qᵀ = (gauge q)ᵀ := by
  ext i j
  change q j i - q 0 i - q j 0 + q 0 0 = q j i - q j 0 - q 0 i + q 0 0
  ring

theorem lowerLeft_eq (q : Phase) : lowerLeft q = C (side qᵀ) := by
  rw [C,side_block,gauge_transpose]
  rfl

private theorem read_equations (t : Fin 4 → ℝ) (z : Space)
    (h : ∀ k, (B z*(B z)ᴴ + E t*(E t)ᴴ) (lo k) (hi k) = 0) : equations t z = 0 := by
  funext i
  have off := h (pairIndex i)
  rw [Matrix.add_apply,side_as_phases,E,SideGram.gram_entry,SideGram.gram_entry] at off
  by_cases realRow : i.val < 3
  · simpa [equations,realRow,side_arg,seed_arg,Complex.re_sum,cis_re,Finset.sum_add_distrib]
      using congrArg Complex.re off
  · simpa [equations,realRow,side_arg,seed_arg,Complex.im_sum,cis_im,Finset.sum_add_distrib]
      using congrArg Complex.im off

theorem horizontal (q : Phase) (t : Fin 4 → ℝ) (g : gram q = (6 : ℂ) • (1 : CM))
    (s : ∀ i, cis (t i) = cis (corner q i)) : equations t (side q) = 0 := by
  apply read_equations
  intro k
  let H := phaseMatrix6 (gauge q)
  have dist : front (lo k) ≠ front (hi k) := by fin_cases k <;> decide
  have off : (H*Hᴴ) (front (lo k)) (front (hi k)) = 0 := by
    change gram (gauge q) _ _ = 0
    rw [gauge_gram q g]
    simp [Matrix.smul_apply,dist]
  let summand (j : Fin 6) := H (front (lo k)) j * star (H (front (hi k)) j)
  have total : (∑ j : Fin (3+3), summand j) = 0 := by
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,summand] using off
  have split := Fin.sum_univ_add (a:=3) (b:=3) summand
  rw [split] at total
  rw [side_block,seed_block q t s,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,add_comm]
  exact total

theorem both (q : Phase) (t : Fin 4 → ℝ) (g : gram q = (6 : ℂ) • (1 : CM))
    (s : ∀ i, cis (t i) = cis (corner q i)) :
    equations t (side q) = 0 ∧ equations (transposeSeed t) (side qᵀ) = 0 := by
  refine ⟨horizontal q t g s,horizontal qᵀ _ (transpose_gram q g) ?_⟩
  have observed : corner qᵀ = transposeSeed (corner q) := by
    funext i
    fin_cases i <;> simp [corner,transposeSeed,gauge] <;> ring
  rw [observed]
  intro i
  fin_cases i <;> first | exact s 0 | exact s 1 | exact s 2 | exact s 3

theorem continuous_side : Continuous side := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [side,gauge] <;> fun_prop

end QatlibOpenQuestions.MUB6.SeedAtlas.ObservedSides
