module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasForcedCompletionData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSideGram
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Enclosing all 36 entries of the prescribed exact first center completion
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed0

open Metric Matrix
open QatlibOpenQuestions.MUB6.SeedSide
open Center Center.Seed0 Trig Trig.Seed0 Orientation
open SideGram

def oneBox := boxOf 1 0 0

private theorem oneBox_mem : oneBox.Mem 1 := by simp [oneBox,boxOf,CBox.Mem,RBall.Mem]

def seedAngles : Fin 4 → Checked :=
  ![horizontalSeed 0 1,horizontalSeed 0 2,horizontalSeed 1 1,horizontalSeed 1 2]

def seedCisBox (u : Fin 4) : CBox :=
  let w := (seedAngles u).val
  ⟨⟨w.endpoint.C D,error⟩,⟨-w.endpoint.S D,error⟩⟩

private theorem phaseAnglesMatch : ∀ u, (seedAngles u).val.angle = -horizontalTheta u := by
  decide +kernel

private theorem original_seed_cis (u : Fin 4) : (seedCisBox u).Mem (cis (horizontalTheta u:ℝ)) := by
  let w := (seedAngles u).val
  have t := w.sound (seedAngles u).property
  have a : w.angle = -horizontalTheta u := phaseAnglesMatch u
  rw [a] at t
  simp only [Rat.cast_neg,Real.cos_neg,Real.sin_neg] at t
  have re : (cis (horizontalTheta u:ℝ)).re = Real.cos (horizontalTheta u:ℝ) := by
    simp [cis,Complex.exp_re]
  have im : (cis (horizontalTheta u:ℝ)).im = Real.sin (horizontalTheta u:ℝ) := by
    simp [cis,Complex.exp_im]
  constructor
  · change |(cis (horizontalTheta u:ℝ)).re-(w.endpoint.C D:ℝ)|≤(error:ℝ)
    simpa only [re] using t.1
  · change |(cis (horizontalTheta u:ℝ)).im-((-w.endpoint.S D:ℚ):ℝ)|≤(error:ℝ)
    rw [im,Rat.cast_neg,show Real.sin (horizontalTheta u:ℝ) - -(w.endpoint.S D:ℝ) =
      -(-Real.sin (horizontalTheta u:ℝ)-(w.endpoint.S D:ℝ)) by ring,abs_neg]
    exact t.2

def seedBoxes : BoxMat :=
  !![oneBox,oneBox,oneBox;oneBox,seedCisBox 0,seedCisBox 1;oneBox,seedCisBox 2,seedCisBox 3]

private theorem exact_seed_boxes : InBox seedBoxes (E (rationalPoint horizontalTheta)) := by
  have e : oneBox.Mem (cis 0) := by simpa [cis] using oneBox_mem
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact e | exact original_seed_cis _

def sideBoxes (c : Side) (t : AngleTable) : BoxMat :=
  let b := phaseBox c t
  !![oneBox,oneBox,oneBox;b 0,b 1,b 2;b 3,b 4,b 5]

private theorem exact_side_boxes (c : Side) (t : AngleTable) (p : Fin 6→ℚ)
    (hm : entryAnglesMatch t p=true) (z : Space) (hz : z∈closedBall (rationalPoint p) c.ε) :
    InBox (sideBoxes c t) (B z) := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact oneBox_mem | exact phase_mem c t p hm z hz _

private theorem seed_contains : ∀ i j, containsRect (seedBoxes i j) (eBox i j) := by decide +kernel
private theorem h_contains : ∀ i j, containsRect (sideBoxes horizontal horizontalSide i j) (bBox i j) :=
  by decide +kernel
private theorem v_contains : ∀ i j, containsRect (sideBoxes vertical verticalSide j i) (cBox i j) :=
  by decide +kernel

theorem seed_stored : InBox eBox (E (rationalPoint horizontalTheta)) :=
  fun i j => rect_mem (exact_seed_boxes i j) (seed_contains i j)

theorem horizontal_stored (h : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε) :
    InBox bBox (B h) :=
  fun i j => rect_mem (exact_side_boxes horizontal horizontalSide _ (by decide +kernel) h hh i j) (h_contains i j)

theorem vertical_stored (v : Space) (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    InBox cBox (C v) :=
  fun i j => rect_mem (exact_side_boxes vertical verticalSide _ (by decide +kernel) v hv j i) (v_contains i j)

noncomputable def actualD (h v : Space) : Mat := forced (B h) (C v) (E (rationalPoint horizontalTheta))

theorem actualD_near (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    ∀ i j, ‖actualD h v i j-dValue i j‖≤4*((1:ℝ)/2^20) := by
  have nz : (B h).det ≠ 0 := (Orientation.Seed0.horizontal_orientation h hh).1
  have nzs : IsUnit ((B h)ᴴ).det := by
    rw [Matrix.det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr (by simpa only [ne_eq,star_eq_zero] using nz)
  exact forced_in_box _ _ _ (horizontal_stored h hh) (vertical_stored v hv) seed_stored nzs


def splitIndices : Fin 6 ≃ (Fin 3 ⊕ Fin 3) := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm

noncomputable def joinBlocks (e b c d : Mat) : Matrix I6 I6 ℂ :=
  (fromBlocks e b c d).submatrix splitIndices splitIndices

/-- On the actual source block layout the left edge of E and the left edge of C are all ones. -/
theorem joined_first_column (t : Fin 4 → ℝ) (h v : Space) (d : Mat) (i : I6) :
    joinBlocks (E t) (B h) (C v) d i 0 = 1 := by
  fin_cases i <;> first | rfl | change cis 0=1; simp [cis]

noncomputable def actualH (h v : Space) : Matrix I6 I6 ℂ :=
  joinBlocks (E (rationalPoint horizontalTheta)) (B h) (C v) (actualD h v)

theorem actual_first_column (h v : Space) (i : I6) : actualH h v i 0=1 :=
  joined_first_column (rationalPoint horizontalTheta) h v (actualD h v) i

private theorem widen {a b eps eps' : ℚ} {z : ℂ} (h : (boxOf a b eps).Mem z)
    (e : eps≤eps') : (boxOf a b eps').Mem z :=
  ⟨h.1.trans ((Rat.cast_le (K:=ℝ)).mpr e),h.2.trans ((Rat.cast_le (K:=ℝ)).mpr e)⟩

private theorem ball_mem {a b eps : ℚ} {z : ℂ} (h : ‖z-point a b‖≤(eps:ℝ)) : (boxOf a b eps).Mem z :=
  ⟨(Complex.abs_re_le_norm (z-point a b)).trans h,(Complex.abs_im_le_norm (z-point a b)).trans h⟩

theorem all_entries (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    ∀ i j, (centerBox (1/2^18) i j).Mem (actualH h v i j) := by
  have e : (1:ℚ)/2^29 ≤ 1/2^18 := by decide +kernel
  have hd := actualD_near h v hh hv
  have a (i j) : (centerBox (1/2^18) (top i) (top j)).Mem (E (rationalPoint horizontalTheta) i j) :=
    widen (seed_stored i j) e
  have b (i j) : (centerBox (1/2^18) (top i) (bottom j)).Mem (B h i j) := widen (horizontal_stored h hh i j) e
  have c (i j) : (centerBox (1/2^18) (bottom i) (top j)).Mem (C v i j) := widen (vertical_stored v hv i j) e
  have d (i j) : (centerBox (1/2^18) (bottom i) (bottom j)).Mem (actualD h v i j) := by
    apply ball_mem
    simpa only [dValue,centerValue,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,
      show (4:ℝ)*(1/2^20)=1/2^18 by norm_num] using hd i j
  intro i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective j
  simp only [actualH,joinBlocks,splitIndices,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rcases i with i|i <;> rcases j with j|j
  · exact a i j
  · exact b i j
  · exact c i j
  · exact d i j

end QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed0
