module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003NumericGram
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003NumericCompletion
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003NumericStoredJacobian
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Batch0002to0004
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGermBatch0002to0004
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasActualCenterBlocks
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterGauge
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasAnchoredSignatures
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSignedEnclosure
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSideGram
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Enclosing all 36 entries of the prescribed exact Seed 3 center completion
oq_supports: mub6
-/

@[expose] public section
set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed3

open Metric Matrix
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig Trig.Record0003 Orientation
open ForcedCompletion.Seed0 (joinBlocks splitIndices joined_first_column)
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
  have nz : (B h).det ≠ 0 := (orientation_in_ball horizontal horizontalSide horizontalCenter true (by decide +kernel) (by decide +kernel) h hh).1
  have nzs : IsUnit ((B h)ᴴ).det := by
    rw [Matrix.det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr (by simpa only [ne_eq,star_eq_zero] using nz)
  exact forced_in_box _ _ _ (horizontal_stored h hh) (vertical_stored v hv) seed_stored nzs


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

/-- The matrix is the very same completion used by the generic physical germ. -/
theorem actualH_eq_whole (h v : Space) :
    actualH h v = PublishedFlat.Physical.whole (rationalPoint horizontalTheta) h v := rfl

end QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed3

open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.CenterPhaseLift.Seed3

open QatlibOpenQuestions.MUB6.SeedSide
open Center Orientation Trig Trig.Record0003 StoredJacobian StoredJacobian.Seed3
open ForcedCompletion.Seed3 (centerBox actualH all_entries)

def fine (i j : S) (cosine : Bool) : ℚ :=
  if i=0 then (if cosine then 1 else 0)
  else if cosine then (angles (withZero i) j).last.C shortD else -(angles (withZero i) j).last.S shortD

private theorem fine_initial : ∀ i j : S,
    let a := angles (withZero i) j
    initial shortD a.first (a.angle/2^16) (1/2^61)=true := by decide +kernel

private theorem fine_boxes : ∀ i j : S,
    |(centerBox (1/2^18) i j).re.m - fine i j true| + (centerBox (1/2^18) i j).re.r + 1/2^29 +
    (|(centerBox (1/2^18) i j).im.m - fine i j false| + (centerBox (1/2^18) i j).im.r + 1/2^29) ≤ 1/130000 :=
  by decide +kernel

private theorem fine_trig (i j : S) :
    |Real.cos (dephase stored i j:ℚ)-(fine i j true:ℝ)|≤1/2^29 ∧
    |Real.sin (dephase stored i j:ℚ)-(fine i j false:ℝ)|≤1/2^29 := by
  by_cases en : i=0
  · subst i
    have z : dephase stored 0 j=0 := by unfold dephase; ring
    simp [z,fine]
  let a := angles (withZero i) j
  have checked := short_ok (withZero i) j
  change a.check=true at checked
  simp only [Short.check,Bool.and_eq_true] at checked
  have initial' := fine_initial i j
  change initial shortD a.first (a.angle/2^16) (1/2^61)=true at initial'
  have ht := computes_sound (d:=shortD) (by norm_num [shortD]) checked.1.2 _ _ (initial_sound initial')
  have xe : 2^(16:ℕ)*((a.angle/2^16:ℚ):ℝ) = a.angle := by push_cast; ring
  have ee : (4:ℝ)^(16:ℕ)*((1/2^61:ℚ):ℝ) = 1/2^29 := by norm_num
  rw [xe,ee] at ht
  have id : (a.angle:ℝ) = -(dephase stored i j:ℚ) := by
    change ((angles (withZero i) j).angle:ℝ)=_
    rw [angle_ok,angle,exact_indices i en]
    simp only [dephase]
    push_cast
    ring
  obtain ⟨c,s⟩ := ht
  rw [id,Real.cos_neg] at c
  rw [id,Real.sin_neg] at s
  have pos : (0:ℝ)≤2/(shortD:ℝ) := by norm_num [shortD]
  simp only [fine,ite_eq_right en,ite_true,Bool.false_eq_true,ite_false,Rat.cast_neg]
  constructor
  · linarith only [c,pos]
  · rw [show Real.sin (dephase stored i j:ℚ) - (-((a.last.S shortD):ℝ)) =
      -(-Real.sin (dephase stored i j:ℚ)-(a.last.S shortD:ℝ)) by ring,abs_neg]
    linarith only [s,pos]

theorem actual_phase_close_fine (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (i j : S) :
    ‖actualH h v i j - unitPhase (dephase stored i j:ℚ)‖≤1/130000 := by
  let b := centerBox (1/2^18) i j
  let z := actualH h v i j
  let a : ℝ := (dephase stored i j:ℚ)
  have mem := all_entries h v hh hv i j
  have re : |z.re-(b.re.m:ℝ)|≤(b.re.r:ℝ) := mem.1
  have im : |z.im-(b.im.m:ℝ)|≤(b.im.r:ℝ) := mem.2
  obtain ⟨c,s⟩ := fine_trig i j
  have num := (Rat.cast_le (K:=ℝ)).mpr (fine_boxes i j)
  push_cast at num
  change |(b.re.m:ℝ)-(fine i j true:ℝ)|+b.re.r+1/2^29+
    (|(b.im.m:ℝ)-(fine i j false:ℝ)|+b.im.r+1/2^29) ≤ 1/130000 at num
  have rc := abs_sub_le z.re (b.re.m:ℝ) (fine i j true:ℝ)
  have ic := abs_sub_le z.im (b.im.m:ℝ) (fine i j false:ℝ)
  have r := abs_sub_le z.re (fine i j true:ℝ) (Real.cos a)
  have t := abs_sub_le z.im (fine i j false:ℝ) (Real.sin a)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |z.re-(unitPhase a).re| + |z.im-(unitPhase a).im| ≤ _
  simp only [unitPhase,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,sub_zero,
    add_zero,Real.exp_zero,one_mul]
  rw [abs_sub_comm] at c s
  linarith only [re,im,num,rc,ic,r,t,c,s]

theorem center_gauge_fine (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    ∃ q : Matrix S S ℝ, (∀ i j, (‖actualH h v i j‖:ℂ)*unitPhase (q i j)=actualH h v i j) ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-NormalGram.lift stored))≤1/7500 :=
  matrix_gauge_of_close (actualH h v) stored (by decide +kernel)
    (1/130000) (1/7500) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (actual_phase_close_fine h v hh hv)

open GramContinuation ObservedSides SignatureContinuation
open MatchedPhaseError (flatten)
open SideGram

theorem actual_phase_anchor (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε)
    (flat : ∀ i j, ‖actualH h v i j‖ = 1) :
    ∃ q : Phase, actualH h v = phaseMatrix6 q ∧
      ‖flatten (NormalBasis.horizontal q)-flatten (NormalGram.lift stored)‖ ≤ 1/7500 ∧
      0 < (sourcePsi (upperRight (NormalBasis.horizontal q))).im ∧
      (sourcePsi (lowerLeft (NormalBasis.horizontal q))).im < 0 := by
  obtain ⟨q, phase, gap⟩ := center_gauge_fine h v hh hv
  have base : actualH h v = phaseMatrix6 q := by
    ext i j
    have polar := phase i j
    rw [flat i j,Complex.ofReal_one,one_mul] at polar
    exact polar.symm
  refine ⟨q, base, ?_, ?_⟩
  · rw [←map_sub,flatten_norm]
    change Real.sqrt (sqMass (NormalBasis.horizontal q-NormalGram.lift stored)) ≤ _
    exact gap
  · obtain ⟨e,f⟩ := joined_center_blocks (rationalPoint horizontalTheta) h v
      (ForcedCompletion.Seed3.actualD h v) q base
    rw [e,f,sourcePsi_horizontal,sourcePsi_vertical]
    exact ⟨(orientation_in_ball horizontal horizontalSide horizontalCenter true
      (by decide +kernel) (by decide +kernel) h hh).2,
      (orientation_in_ball vertical verticalSide verticalCenter false
      (by decide +kernel) (by decide +kernel) v hv).2⟩

#print axioms actual_phase_anchor
run_cmd do
  for ax in ← Lean.collectAxioms ``actual_phase_anchor do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.CenterPhaseLift.Seed3
