import QatlibOpenQuestions.OpenQuestions.MUB6.FourierPilotPhysicalCenters
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox
open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Orientation SideGram ForcedCompletion
open ForcedCompletion.Seed0 (joinBlocks splitIndices top bottom)
open PublishedFlat.Physical (whole)

/-- Dyadic approximations of the full center and a right inverse of the adjoint side. -/
structure Tables where
  re : Matrix (Fin 6) (Fin 6) ℤ
  im : Matrix (Fin 6) (Fin 6) ℤ
  yr : Matrix (Fin 3) (Fin 3) ℤ
  yi : Matrix (Fin 3) (Fin 3) ℤ

def dyadic (a : ℤ) : ℚ := (a:ℚ)/2^44

def box (s : Tables) (e : ℚ) (i j : Fin 6) : CBox := boxOf (dyadic (s.re i j)) (dyadic (s.im i j)) e
def input (s : Tables) (row col : Fin 3 → Fin 6) : BoxMat := fun i j => box s (1/2^36) (row i) (col j)
def output (s : Tables) : BoxMat := fun i j => box s 0 (bottom i) (bottom j)
def inverseBox (s : Tables) : BoxMat := fun i j => boxOf (dyadic (s.yr i j)) (dyadic (s.yi i j)) 0
def dvalue (s : Tables) : Mat := fun i j => point (dyadic (s.re (bottom i) (bottom j))) (dyadic (s.im (bottom i) (bottom j)))
def yvalue (s : Tables) : Mat := fun i j => point (dyadic (s.yr i j)) (dyadic (s.yi i j))

def oneBox := boxOf 1 0 0

private theorem oneBox_mem : oneBox.Mem 1 := by simp [oneBox,boxOf,CBox.Mem,RBall.Mem]

def seedAngles (horizontalSeed : AngleTable) : Fin 4 → Checked :=
  ![horizontalSeed 0 1,horizontalSeed 0 2,horizontalSeed 1 1,horizontalSeed 1 2]

def seedCisBox (horizontalSeed : AngleTable) (u : Fin 4) : CBox :=
  let w := (seedAngles horizontalSeed u).val
  ⟨⟨w.endpoint.C D,error⟩,⟨-w.endpoint.S D,error⟩⟩

private theorem original_seed_cis (horizontalSeed : AngleTable) (horizontalTheta : Fin 4 → ℚ)
    (phaseAnglesMatch : ∀ u, (seedAngles horizontalSeed u).val.angle = -horizontalTheta u) (u : Fin 4) : (seedCisBox horizontalSeed u).Mem (cis (horizontalTheta u:ℝ)) := by
  let w := (seedAngles horizontalSeed u).val
  have t := w.sound (seedAngles horizontalSeed u).property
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

def seedBoxes (horizontalSeed : AngleTable) : BoxMat :=
  !![oneBox,oneBox,oneBox;oneBox,seedCisBox horizontalSeed 0,seedCisBox horizontalSeed 1;oneBox,seedCisBox horizontalSeed 2,seedCisBox horizontalSeed 3]

private theorem exact_seed_boxes (horizontalSeed : AngleTable) (horizontalTheta : Fin 4 → ℚ)
    (phaseAnglesMatch : ∀ u, (seedAngles horizontalSeed u).val.angle = -horizontalTheta u) : InBox (seedBoxes horizontalSeed) (E (rationalPoint horizontalTheta)) := by
  have e : oneBox.Mem (cis 0) := by simpa [cis] using oneBox_mem
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact e | exact original_seed_cis horizontalSeed horizontalTheta phaseAnglesMatch _

def sideBoxes (c : Side) (t : AngleTable) : BoxMat :=
  let b := phaseBox c t
  !![oneBox,oneBox,oneBox;b 0,b 1,b 2;b 3,b 4,b 5]

private theorem exact_side_boxes (c : Side) (t : AngleTable) (p : Fin 6→ℚ)
    (hm : entryAnglesMatch t p=true) (z : Space) (hz : z∈closedBall (rationalPoint p) c.ε) :
    InBox (sideBoxes c t) (B z) := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact oneBox_mem | exact phase_mem c t p hm z hz _

private theorem precise_near (e b c : Mat) (eqE eqB eqC dq yq : BoxMat) (d₀ y : Mat)
    (he : InBox eqE e) (hb : InBox eqB b) (hc : InBox eqC c) (hd : InBox dq d₀) (hy : InBox yq y)
    (invertible : IsUnit (bᴴ).det)
    (numR : ∀ i j, mag (zeroBox - abox eqC (adjBox eqE) i j - abox dq (adjBox eqB) i j) ≤ 1/2^28)
    (numY : ∀ i j, mag (yq i j) ≤ 1)
    (numE : ∀ i j, mag (identityBox i j - abox (adjBox eqB) yq i j) ≤ 1/24) :
    ∀ i j, ‖forced b c e i j - d₀ i j‖ ≤ 4*((1:ℝ)/2^28) := by
  apply solution_near bᴴ (-(c*eᴴ)) (forced b c e) d₀ y (forced_equation b c e invertible)
    (1/2^28) (by norm_num)
  · intro i j
    have hh := CBox.sub_mem (CBox.sub_mem zero_mem (product_mem hc (adj_mem he) i j))
      (product_mem hd (adj_mem hb) i j)
    have val := (mag_bound hh).trans ((Rat.cast_le (K:=ℝ)).mpr (numR i j))
    simpa using val
  · intro i j
    exact (mag_bound (hy i j)).trans (by exact_mod_cast numY i j)
  · intro i j
    have hh := CBox.sub_mem (identity_mem i j) (product_mem (adj_mem hb) hy i j)
    have val := (mag_bound hh).trans ((Rat.cast_le (K:=ℝ)).mpr (numE i j))
    simpa only [Matrix.sub_apply,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using val

private theorem widen {a b eps eps' : ℚ} {z : ℂ} (h : (boxOf a b eps).Mem z)
    (e : eps≤eps') : (boxOf a b eps').Mem z :=
  ⟨h.1.trans ((Rat.cast_le (K:=ℝ)).mpr e),h.2.trans ((Rat.cast_le (K:=ℝ)).mpr e)⟩

private theorem ball_mem {a b eps : ℚ} {z : ℂ} (h : ‖z-point a b‖≤(eps:ℝ)) : (boxOf a b eps).Mem z :=
  ⟨(Complex.abs_re_le_norm (z-point a b)).trans h,(Complex.abs_im_le_norm (z-point a b)).trans h⟩


/-- Exact rational tests of the three prescribed blocks and the forced fourth block. -/
structure Checks (s : Tables) (a b : Side) (θ : Fin 4 → ℚ) (h v : Fin 6 → ℚ) (hs vs es : AngleTable) : Prop where
  angles : ∀ u, (seedAngles es u).val.angle = -θ u
  hm : entryAnglesMatch hs h = true
  vm : entryAnglesMatch vs v = true
  orient : orientationCheck a hs true = true
  ebox : ∀ i j, containsRect (seedBoxes es i j) (input s top top i j)
  bbox : ∀ i j, containsRect (sideBoxes a hs i j) (input s top bottom i j)
  cbox : ∀ i j, containsRect (sideBoxes b vs j i) (input s bottom top i j)
  residual : ∀ i j, mag (zeroBox-abox (input s bottom top) (adjBox (input s top top)) i j-
    abox (output s) (adjBox (input s top bottom)) i j) ≤ 1/2^28
  size : ∀ i j, mag (inverseBox s i j) ≤ 1
  inverse : ∀ i j, mag (identityBox i j-abox (adjBox (input s top bottom)) (inverseBox s) i j) ≤ 1/24

/-- All 36 physical entries, including the inverse-defined bottom-right block, satisfy the same rectangular error. -/
theorem encloses {s : Tables} {a b : Side} {θ : Fin 4 → ℚ} {h0 v0 : Fin 6 → ℚ} {hs vs es : AngleTable}
    (check : Checks s a b θ h0 v0 hs vs es) (h v : Space)
    (hh : h ∈ closedBall (rationalPoint h0) a.ε) (hv : v ∈ closedBall (rationalPoint v0) b.ε) :
    ∀ i j, (box s (1/2^26) i j).Mem (whole (rationalPoint θ) h v i j) := by
  have est : InBox (input s top top) (E (rationalPoint θ)) :=
    fun i j => rect_mem (exact_seed_boxes es θ check.angles i j) (check.ebox i j)
  have bst : InBox (input s top bottom) (B h) :=
    fun i j => rect_mem (exact_side_boxes a hs h0 check.hm h hh i j) (check.bbox i j)
  have cst : InBox (input s bottom top) (C v) :=
    fun i j => rect_mem (exact_side_boxes b vs v0 check.vm v hv j i) (check.cbox i j)
  have det := (orientation_in_ball a hs h0 true check.hm check.orient h hh).1
  have inv : IsUnit ((B h)ᴴ).det := by
    rw [Matrix.det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr (by simpa only [B,ne_eq,star_eq_zero] using det)
  have hd := precise_near _ _ _ _ _ _ _ _ (dvalue s) (yvalue s) est bst cst
    (fun i j => point_mem _ _) (fun i j => point_mem _ _) inv check.residual check.size check.inverse
  have tiny : (1:ℚ)/2^36 ≤ 1/2^26 := by decide +kernel
  have d (i j) : (box s (1/2^26) (bottom i) (bottom j)).Mem (forced (B h) (C v) (E (rationalPoint θ)) i j) := by
    apply ball_mem
    simpa only [dvalue,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,
      show (4:ℝ)*(1/2^28)=1/2^26 by norm_num] using hd i j
  intro i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective j
  simp only [whole,joinBlocks,splitIndices,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rcases i with i|i <;> rcases j with j|j
  · exact widen (est i j) tiny
  · exact widen (bst i j) tiny
  · exact widen (cst i j) tiny
  · exact d i j

#print axioms encloses
run_cmd do
  for ax in ← Lean.collectAxioms ``encloses do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox
