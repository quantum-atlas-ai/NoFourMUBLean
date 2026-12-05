module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasActualCenterBlocks
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Full row and column orthogonality of the specified forced center completion
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion

open Matrix

private theorem six3 : (6:ℂ) • (1:Mat) = (6:Mat) := by
  ext i j
  simp [Matrix.one_apply,Matrix.ofNat_apply]

/-- The two complementary Gram identities force both Gram matrices of the unique block completion. -/
theorem full_row_gram (e b c : Mat)
    (hb : b*bᴴ = (6:ℂ) • (1:Mat) - e*eᴴ)
    (hc : cᴴ*c = (6:ℂ) • (1:Mat) - eᴴ*e)
    (ib : IsUnit b.det) (ic : IsUnit c.det) :
    let h := Matrix.fromBlocks e b c (forced b c e)
    h*hᴴ = (6:ℂ) • (1:Matrix (I ⊕ I) (I ⊕ I) ℂ) := by
  let d := forced b c e
  have ibs : IsUnit bᴴ.det := by rw [Matrix.det_conjTranspose]; exact ib.map (starRingEnd ℂ)
  have db : d*bᴴ = -(c*eᴴ) := forced_equation b c e ibs
  rw [six3] at hb hc
  have right : (eᴴ*b+cᴴ*d)*bᴴ=0 := by
    calc
      _ = eᴴ*(b*bᴴ)+cᴴ*(d*bᴴ) := by noncomm_ring
      _ = eᴴ*(6-e*eᴴ)-(cᴴ*c)*eᴴ := by rw [hb,db]; noncomm_ring
      _ = 0 := by rw [hc]; noncomm_ring
  have off : eᴴ*b+cᴴ*d=0 := by
    have x := congrArg (fun q : Mat => q*(bᴴ)⁻¹) right
    simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv bᴴ ibs,Matrix.mul_one,Matrix.zero_mul] using x
  have crossed : bᴴ*e+dᴴ*c=0 := by
    simpa only [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose off
  have dc : dᴴ*c=-(bᴴ*e) := by
    calc
      _ = (bᴴ*e+dᴴ*c)-bᴴ*e := by abel
      _ = _ := by rw [crossed,zero_sub]
  have bottom : (c*cᴴ+d*dᴴ)*c=6*c := by
    calc
      _ = c*(cᴴ*c)+d*(dᴴ*c) := by noncomm_ring
      _ = 6*c-c*eᴴ*e-(d*bᴴ)*e := by rw [hc,dc]; noncomm_ring
      _ = _ := by rw [db]; noncomm_ring
  have bot : c*cᴴ+d*dᴴ=(6:Mat) := by
    have x := congrArg (fun q : Mat => q*c⁻¹) bottom
    simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv c ic,Matrix.mul_one] using x
  have offrow : c*eᴴ+d*bᴴ=0 := by rw [db,add_neg_cancel]
  have onrow : e*cᴴ+b*dᴴ=0 := by
    simpa only [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose offrow
  have upper : e*eᴴ+b*bᴴ=(6:Mat) := by rw [hb]; abel
  change (fromBlocks e b c d)*(fromBlocks e b c d)ᴴ=_
  rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,upper,onrow,offrow,bot]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.one_apply,Matrix.ofNat_apply]

theorem joined_gram (e b c : Mat)
    (hb : b*bᴴ = (6:ℂ) • (1:Mat) - e*eᴴ) (hc : cᴴ*c = (6:ℂ) • (1:Mat) - eᴴ*e)
    (ib : IsUnit b.det) (ic : IsUnit c.det) :
    let h := Seed0.joinBlocks e b c (forced b c e)
    h*hᴴ = (6:ℂ) • 1 ∧ hᴴ*h = (6:ℂ) • 1 := by
  let h := Seed0.joinBlocks e b c (forced b c e)
  have row : h*hᴴ=(6:ℂ) • 1 := by
    dsimp only [h,Seed0.joinBlocks]
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,full_row_gram e b c hb hc ib ic]
    ext i j
    change (6:ℂ)*((1:Matrix (I ⊕ I) (I ⊕ I) ℂ) (Seed0.splitIndices i) (Seed0.splitIndices j))=6*((1:Matrix (Fin 6) (Fin 6) ℂ) i j)
    simp only [Matrix.one_apply,Seed0.splitIndices.injective.eq_iff]
  have r : h*((6⁻¹:ℂ) • hᴴ)=1 := by
    rw [Matrix.mul_smul,row,smul_smul]; norm_num
  have l := mul_eq_one_comm.mp r
  rw [Matrix.smul_mul] at l
  refine ⟨row,?_⟩
  calc hᴴ*h = (6:ℂ) • ((6⁻¹:ℂ) • (hᴴ*h)) := by rw [smul_smul]; norm_num
       _ = _ := by rw [l]

open QatlibOpenQuestions.MUB6.SeedSide
open Metric Center.Seed0 Neighborhood.Seed0 Orientation SideGram

theorem physical_orthogonal_completion (w : Fin 4 → ℝ)
    (hw : Real.sqrt (∑ k, w k^2)≤smallRadius) :
    ∃ h v : Space, h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
      v ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
      (let m := Seed0.joinBlocks (E (physicalSeed w)) (B h) (C v) (forced (B h) (C v) (E (physicalSeed w)))
       m*mᴴ=(6:ℂ) • 1 ∧ mᴴ*m=(6:ℂ) • 1) := by
  obtain ⟨h,v,hh,hv,ib,ic,hb,hc,_,_⟩ := SideGram.Seed0.physical_side_candidates w hw
  exact ⟨h,v,hh,hv,joined_gram _ _ _ hb hc (isUnit_iff_ne_zero.mpr ib) (isUnit_iff_ne_zero.mpr ic)⟩

end QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion
