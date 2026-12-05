module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalGerm
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.Ring

/-!
# The actual angle roots supply the native flatness circuit's four rows
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.SpecifiedSides

open Filter Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide
open Orientation SideGram Neighborhood SideGerm
open scoped Topology

abbrev Row := Fin 3 → ℂ
noncomputable def firstRow (z : Space) : Row := ![phase z 0,phase z 1,phase z 2]
noncomputable def secondRow (z : Space) : Row := ![phase z 3,phase z 4,phase z 5]
noncomputable def params (t : Parameter) : Fin 4 → ℂ := fun i => cis (t i)

def rowSum (x : Row) := x 0+x 1+x 2
def rowCross (x y : Row) := y 0*star (x 0)+y 1*star (x 1)+y 2*star (x 2)
def rowProduct (x : Row) := x 0*x 1*x 2
def rowMinor (x y : Row) :=
  x 1*y 2-x 2*y 1-x 0*y 2+x 2*y 0+x 0*y 1-x 1*y 0
def rowPermanent (x y : Row) :=
  x 0*y 1+x 0*y 2+x 1*y 0+x 1*y 2+x 2*y 0+x 2*y 1
def sideT (x y : Row) :=
  -rowPermanent x y*rowMinor x y^2*star (rowProduct x)*star (rowProduct y)

/-- The three ordered lower Gram entries as used by `sS/rS` in the source circuit. -/
def Matches (ρ : Fin 4 → ℂ) (x y : Row) : Prop :=
  rowSum x = -(1+ρ 0+ρ 1) ∧ rowSum y = -(1+ρ 2+ρ 3) ∧
    rowCross x y = -(1+ρ 2*star (ρ 0)+ρ 3*star (ρ 1))

theorem cis_zero : cis 0=1 := by simp [cis]

theorem matches_of_zero {t : Parameter} {z : Space} (hz : equations t z=0) :
    Matches (params t) (firstRow z) (secondRow z) := by
  have g := horizontal_gram hz
  have k1 := congrArg (fun m : M3 => m 1 0) g
  have k2 := congrArg (fun m : M3 => m 2 0) g
  have k3 := congrArg (fun m : M3 => m 2 1) g
  simp [Matrix.mul_apply, Fin.sum_univ_three, B,sideMatrix,E,phaseMatrix,seedPhases,cis_zero,
    Matrix.vecMul,dotProduct] at k1 k2 k3
  unfold Matches
  dsimp [params,firstRow,secondRow,rowSum,rowCross]
  exact ⟨eq_neg_of_add_eq_zero_left k1,eq_neg_of_add_eq_zero_left k2,eq_neg_of_add_eq_zero_left k3⟩

theorem rows_unit (z : Space) :
    (∀ j, Complex.normSq (firstRow z j)=1) ∧ (∀ j, Complex.normSq (secondRow z j)=1) := by
  constructor <;> intro j <;> fin_cases j <;> simp [firstRow,secondRow,phase,Complex.normSq_eq_norm_sq]

theorem sideT_im (z : Space) : (sideT (firstRow z) (secondRow z)).im = -(signature (B z)).im := by
  have algebra : sideT (firstRow z) (secondRow z) = -indicator star (phase z) := by
    simp [sideT,firstRow,secondRow,rowMinor,rowPermanent,rowProduct,indicator,fullProduct,
      positiveTerms,negativeTerms]
    ring
  have one (j : Fin 6) : Complex.normSq (phase z j)=1 := by simp [phase,Complex.normSq_eq_norm_sq]
  rw [algebra,Complex.neg_im,B,signature_im]
  simp [fullProduct,Complex.normSq_mul,one]

/-- Source `sv,tv,rv` are precisely the horizontal formulas with coordinates 1,2 exchanged. -/
theorem transposed_params (t : Parameter) :
    params (transposeSeed t)=![params t 0,params t 2,params t 1,params t 3] := by
  funext i
  fin_cases i <;> rfl

/-- All point-dependent hypotheses of the original specified-side theorem. -/
structure Witness (t : Parameter) (h v : Space) : Prop where
  horizontal_unit : ∀ j, Complex.normSq (firstRow h j)=1
  horizontal_second_unit : ∀ j, Complex.normSq (secondRow h j)=1
  vertical_unit : ∀ j, Complex.normSq (firstRow v j)=1
  vertical_second_unit : ∀ j, Complex.normSq (secondRow v j)=1
  horizontal_moments : Matches (params t) (firstRow h) (secondRow h)
  vertical_moments : Matches ![params t 0,params t 2,params t 1,params t 3] (firstRow v) (secondRow v)
  horizontal_orientation : (sideT (firstRow h) (secondRow h)).im<0
  vertical_orientation : 0<(sideT (firstRow v) (secondRow v)).im

theorem witness_of_roots {t : Parameter} {h v : Space} (he : equations t h=0)
    (ve : equations (transposeSeed t) v=0) (hs : 0<(signature (B h)).im)
    (vs : (signature (B v)).im<0) : Witness t h v := by
  refine ⟨(rows_unit h).1,(rows_unit h).2,(rows_unit v).1,(rows_unit v).2,matches_of_zero he,?_,?_,?_⟩
  · rw [←transposed_params]; exact matches_of_zero ve
  · rw [sideT_im]; exact neg_neg_of_pos hs
  · rw [sideT_im]; exact neg_pos.mpr vs

/-- The same four analytic side rows are preserved on a common neighborhood of the first source center. -/
theorem first_specified_sides :
    ∃ h v : Parameter → Space, AnalyticAt ℝ h sourceTheta ∧ AnalyticAt ℝ v sourceTheta ∧
      ∀ᶠ t in 𝓝 sourceTheta, Witness t (h t) (v t) := by
  obtain ⟨h,v,ah,av,near⟩ := first_local_branches
  exact ⟨h,v,ah,av,near.mono (fun _ a => witness_of_roots a.1 a.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1)⟩

theorem first_center_specified_sides : ∃ h v, Witness sourceTheta h v := by
  obtain ⟨h,v,_,_,near⟩ := first_specified_sides
  exact ⟨_,_,near.self_of_nhds⟩

/-- The same witnesses belong to the two prescribed source root boxes, with their exact equations. -/
theorem specified_center_in_boxes :
    ∃ h v : Space,
      h∈closedBall (rationalPoint Center.Seed0.horizontalCenter) Center.Seed0.horizontal.ε ∧
      v∈closedBall (rationalPoint Center.Seed0.verticalCenter) Center.Seed0.vertical.ε ∧
      equations sourceTheta h=0 ∧ equations (transposeSeed sourceTheta) v=0 ∧
      Witness sourceTheta h v := by
  obtain ⟨⟨h,⟨hb,he,_,hs⟩,_⟩,⟨v,⟨vb,ve,_,vs⟩,_⟩⟩ := Orientation.Seed0.oriented_center_roots
  have vt : equations (transposeSeed sourceTheta) v=0 := by rw [transposes_at_center]; exact ve
  exact ⟨h,v,hb,vb,he,vt,witness_of_roots he vt hs vs⟩

theorem circle_params (t : Parameter) (i : Fin 4) : ((Circle.exp (t i):Circle):ℂ)=params t i := rfl

def sideMat (x y : Row) : M3 := Matrix.of ![fun _ => 1,x,y]

theorem actual_sideMat (z : Space) : B z=sideMat (firstRow z) (secondRow z) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> rfl

/-- The lower block is the native forced completion after relabeling sum indices. -/
theorem actual_completion (h v : Space) :
    let e := E sourceTheta
    let b := sideMat (firstRow h) (secondRow h)
    let c := (sideMat (firstRow v) (secondRow v))ᵀ
    ForcedCompletion.Seed0.actualH h v =
      (fromBlocks e b c (-c * eᴴ * (b⁻¹)ᴴ)).submatrix
        ForcedCompletion.Seed0.splitIndices ForcedCompletion.Seed0.splitIndices := by
  dsimp only
  rw [←actual_sideMat,←actual_sideMat]
  unfold ForcedCompletion.Seed0.actualH ForcedCompletion.Seed0.joinBlocks ForcedCompletion.Seed0.actualD
  simp only [ForcedCompletion.forced, sourceTheta,C,Matrix.conjTranspose_nonsing_inv,Matrix.neg_mul]

end QatlibOpenQuestions.MUB6.SeedAtlas.SpecifiedSides
