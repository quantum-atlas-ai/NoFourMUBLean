module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasComplexBox
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterTube

/-!
# Genuine orientation and nonvanishing determinant checks on the two seed-zero centers
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Orientation

open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas.Center
open QatlibOpenQuestions.MUB6.SeedAtlas.Trig
open Metric

def entry (s : AngleTable) (j : Fin 6) : Checked := s (if j.val<3 then 0 else 1) (rowId j)

def entryAnglesMatch (s : AngleTable) (p : Fin 6 → ℚ) : Bool :=
  decide (∀ j, (entry s j).val.angle = -p j)

def phaseBox (c : Side) (s : AngleTable) (j : Fin 6) : CBox :=
  let w := (entry s j).val
  let r := error+radiusQ c
  ⟨⟨w.endpoint.C D,r⟩,⟨-w.endpoint.S D,r⟩⟩

noncomputable def phase (x : Space) (j : Fin 6) : ℂ :=
  Complex.exp ((x j : ℂ)*Complex.I)

theorem phase_mem (c : Side) (s : AngleTable) (p : Fin 6 → ℚ)
    (hm : entryAnglesMatch s p = true) (z : Space) (hz : z ∈ closedBall (rationalPoint p) c.ε)
    (j : Fin 6) : (phaseBox c s j).Mem (phase z j) := by
  simp only [entryAnglesMatch,decide_eq_true_eq] at hm
  let w := (entry s j).val
  have csg := w.sound (entry s j).property
  have angle : (w.angle:ℝ) = -(p j:ℝ) := by exact_mod_cast hm j
  rw [angle,Real.cos_neg,Real.sin_neg] at csg
  have dn : ‖z-rationalPoint p‖ ≤ c.ε := by simpa only [mem_closedBall,dist_eq_norm] using hz
  have dx : |z j-(p j:ℝ)| ≤ c.ε := (norm_le_pi_norm (z-rationalPoint p) j).trans dn
  have rr : (radiusQ c:ℝ) = c.ε := by simp [radiusQ,Side.ε]
  have ec := (Real.abs_cos_sub_cos_le (z j) (p j)).trans dx
  have es := (Real.abs_sin_sub_sin_le (z j) (p j)).trans dx
  have er : |Real.cos (z j)-(w.endpoint.C D:ℝ)| ≤ (error:ℝ)+c.ε := by
    have e := abs_sub_le (Real.cos (z j)) (Real.cos (p j:ℝ)) (w.endpoint.C D:ℝ)
    linarith only [ec,csg.1,e]
  have ei : |Real.sin (z j)-(-(w.endpoint.S D:ℝ))| ≤ (error:ℝ)+c.ε := by
    have h : |Real.sin (p j:ℝ)-(-(w.endpoint.S D:ℝ))| ≤ (error:ℝ) := by
      rw [show Real.sin (p j:ℝ)-(-(w.endpoint.S D:ℝ)) = -(-Real.sin (p j:ℝ)-(w.endpoint.S D:ℝ)) by ring,abs_neg]
      exact csg.2
    have e := abs_sub_le (Real.sin (z j)) (Real.sin (p j:ℝ)) (-(w.endpoint.S D:ℝ))
    linarith only [es,h,e]
  constructor
  · change |(Complex.exp ((z j:ℂ)*Complex.I)).re-(w.endpoint.C D:ℝ)| ≤ ((error+radiusQ c:ℚ):ℝ)
    simpa [Complex.exp_re,rr] using er
  · change |(Complex.exp ((z j:ℂ)*Complex.I)).im-((-w.endpoint.S D:ℚ):ℝ)| ≤ ((error+radiusQ c:ℚ):ℝ)
    simpa [Complex.exp_im,rr] using ei

/-- All six factors of the signature denominator lie on the unit circle. Its
imaginary part therefore has the same interval as the polynomial indicator. -/
theorem signature_interval (c : Side) (s : AngleTable) (p : Fin 6 → ℚ)
    (hm : entryAnglesMatch s p = true) (z : Space) (hz : z ∈ closedBall (rationalPoint p) c.ε) :
    (indicator CBox.conj (phaseBox c s)).im.Mem (signature (sideMatrix (phase z))).im := by
  rw [signature_im]
  have one (j : Fin 6) : Complex.normSq (phase z j) = 1 := by
    simp [phase,Complex.normSq_eq_norm_sq]
  simp only [fullProduct,Complex.normSq_mul,one,one_mul,div_one]
  exact (indicator_mem _ _ (phase_mem c s p hm z hz)).2

def orientationCheck (c : Side) (s : AngleTable) (positive : Bool) : Bool :=
  let bounds := (indicator CBox.conj (phaseBox c s)).im
  decide (if positive then bounds.r < bounds.m else bounds.m < -bounds.r)

/-- The actual published sign and nonvanishing determinant at every point in the tube. -/
theorem orientation_in_ball (c : Side) (s : AngleTable) (p : Fin 6 → ℚ) (positive : Bool)
    (hm : entryAnglesMatch s p = true) (hc : orientationCheck c s positive = true)
    (z : Space) (hz : z ∈ closedBall (rationalPoint p) c.ε) :
    (sideMatrix (phase z)).det ≠ 0 ∧
    (if positive then 0 < (signature (sideMatrix (phase z))).im
      else (signature (sideMatrix (phase z))).im < 0) := by
  let box := (indicator CBox.conj (phaseBox c s)).im
  let u := indicator star (phase z)
  have contains := (indicator_mem _ _ (phase_mem c s p hm z hz)).2
  change |u.im-(box.m:ℝ)| ≤ (box.r:ℝ) at contains
  obtain ⟨lo,hi⟩ := abs_le.mp contains
  have sn : (if positive then 0 < u.im else u.im < 0) := by
    cases positive
    · change decide (box.m < -box.r) = true at hc
      have hh := (Rat.cast_lt (K:=ℝ)).mpr (of_decide_eq_true hc)
      push_cast at hh; simp; linarith
    · change decide (box.r < box.m) = true at hc
      have hh := (Rat.cast_lt (K:=ℝ)).mpr (of_decide_eq_true hc)
      simp; linarith
  have nz : u.im ≠ 0 := by
    cases positive
    · exact ne_of_lt sn
    · exact ne_of_gt sn
  have hp : fullProduct (phase z) ≠ 0 := by
    intro h
    apply nz
    simp [u,indicator,h]
  have hd : (sideMatrix (phase z)).det ≠ 0 := by
    rw [det_formula]
    intro h
    apply nz
    simp [u,indicator,h]
  refine ⟨hd,?_⟩
  rw [signature_im]
  have pos := Complex.normSq_pos.mpr hp
  change (if positive then 0 < u.im / _ else u.im / _ < 0)
  cases positive
  · exact div_neg_of_neg_of_pos sn pos
  · exact div_pos sn pos

namespace Seed0

open QatlibOpenQuestions.MUB6.SeedAtlas.Center.Seed0 QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Seed0
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Exact shared lower and upper hundredths on each full original tube. -/
theorem signed_signature_range (v : Bool) :
    let c := if v then vertical else horizontal
    let t := if v then verticalSide else horizontalSide
    let b := (indicator CBox.conj (phaseBox c t)).im
    if v then (-870/100:ℚ) < b.m-b.r ∧ b.m+b.r < -869/100
      else (869/100:ℚ) < b.m-b.r ∧ b.m+b.r < 870/100 := by
  cases v <;> decide +kernel

theorem horizontal_signature_range (z : Space)
    (hz : z ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε) :
    ((869/100:ℚ):ℝ) < (signature (sideMatrix (phase z))).im ∧
    (signature (sideMatrix (phase z))).im < ((870/100:ℚ):ℝ) :=
  RBall.within (signature_interval _ horizontalSide _ (by decide +kernel) z hz)
    (signed_signature_range false)

theorem vertical_signature_range (z : Space)
    (hz : z ∈ closedBall (rationalPoint verticalCenter) vertical.ε) :
    ((-870/100:ℚ):ℝ) < (signature (sideMatrix (phase z))).im ∧
    (signature (sideMatrix (phase z))).im < ((-869/100:ℚ):ℝ) :=
  RBall.within (signature_interval _ verticalSide _ (by decide +kernel) z hz)
    (signed_signature_range true)

theorem horizontal_orientation (z : Space)
    (hz : z ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε) :
    (sideMatrix (phase z)).det ≠ 0 ∧ 0 < (signature (sideMatrix (phase z))).im :=
  orientation_in_ball _ horizontalSide _ true (by decide +kernel) (by decide +kernel) z hz

theorem vertical_orientation (z : Space)
    (hz : z ∈ closedBall (rationalPoint verticalCenter) vertical.ε) :
    (sideMatrix (phase z)).det ≠ 0 ∧ (signature (sideMatrix (phase z))).im < 0 :=
  orientation_in_ball _ verticalSide _ false (by decide +kernel) (by decide +kernel) z hz

/-- The vertical block used in the completion is the transpose of the vertical side. -/
theorem vertical_completion_block_nonsingular (z : Space)
    (hz : z ∈ closedBall (rationalPoint verticalCenter) vertical.ε) :
    ((sideMatrix (phase z)).transpose).det ≠ 0 := by
  simpa using (vertical_orientation z hz).1

/-- Each actual root has the source determinant and sign, together with uniqueness
of its side-equation solution in the closed box. -/
theorem oriented_center_roots :
    (∃! z, z ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
      equations (rationalPoint horizontalTheta) z = 0 ∧ (sideMatrix (phase z)).det ≠ 0 ∧
      0 < (signature (sideMatrix (phase z))).im) ∧
    (∃! z, z ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
      equations (rationalPoint verticalTheta) z = 0 ∧ (sideMatrix (phase z)).det ≠ 0 ∧
      (signature (sideMatrix (phase z))).im < 0) := by
  constructor
  · obtain ⟨x,⟨hb,hf⟩,hu⟩ := center_sides_have_unique_zero false
    exact ⟨x,⟨hb,hf,horizontal_orientation x hb⟩,fun y hy => hu y ⟨hy.1,hy.2.1⟩⟩
  · obtain ⟨x,⟨hb,hf⟩,hu⟩ := center_sides_have_unique_zero true
    exact ⟨x,⟨hb,hf,vertical_orientation x hb⟩,fun y hy => hu y ⟨hy.1,hy.2.1⟩⟩

end Seed0
end QatlibOpenQuestions.MUB6.SeedAtlas.Orientation
