import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003CenterGauge
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Metric Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed3.Fine
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig Trig.Record0003 Orientation
open ForcedCompletion
open ForcedCompletion.Seed3
open SideGram
def fineRe : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of ![![1208925819614629174706176, 1208925819614629174706176, 1208925819614629174706176, 1208925819614629174706176, 1208925819614629174706176, 1208925819614629174706176],
  ![1208925819614629174706176, 1125349595147192298508319, -643916852788253447246171, 682003424140098902619868, -1187244610331086577983711, -1185117375782580350604481],
  ![1208925819614629174706176, -621500595749734310246473, -385534717281009200164220, -679035467004997620874083, 1200721964885147850387864, -723577004464035893809264],
  ![1208925819614629174706176, -338658542782650985781607, -773413565125914049740521, -716474040618767603665648, 1160475399687292711682925, -540855070774589247201324],
  ![1208925819614629174706176, -465603906872678488774419, -589023066173124836167521, 712551210657991907299628, -1208415895786057441757979, 341565838559239684694114],
  ![1208925819614629174706176, -908512369356757688411996, 1182962381753672358612257, -1207970946788954760085941, -1174462678069925717035274, 899057792847336632214779]]

def fineIm : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of ![![0, 0, 0, 0, 0, 0],
  ![0, -441689852762040828565834, -1023167984265620801937633, 998184835985842493610608, 227929534222068965700031, 238743466819750171192827],
  ![0, -1036937146992829191131937, 1145803045510857081438602, 1000206214677857170909321, -140600143574794014945000, -968471969621091046270985],
  ![0, 1160522308588350347232473, -929157195855537904578717, -973738458956161116965802, -338819249824329120999449, 1081192596047677795311495],
  ![0, 1115667799676857687936589, 1055724142400330598110527, -976612722383203934031268, -35109260067442016358269, -1159669959626542335657579],
  ![0, -797563108510338015471292, -249202007790028973032779, -48039869324334613522859, 286599119244496186602687, 808205866380205415424243]]

def fineRat (a : ℤ) : ℚ := (a:ℚ)/2^80
def fineBox (i j : I6) : CBox := boxOf (fineRat (fineRe i j)) (fineRat (fineIm i j)) (1/2^70)
def dMid : Mat := fun i j => point (fineRat (fineRe (bottom i) (bottom j))) (fineRat (fineIm (bottom i) (bottom j)))
def dFine : BoxMat := fun i j => boxOf (fineRat (fineRe (bottom i) (bottom j))) (fineRat (fineIm (bottom i) (bottom j))) 0

def exactEBox := seedBoxes
def exactBBox := sideBoxes horizontal horizontalSide
def exactCBox : BoxMat := fun i j => sideBoxes vertical verticalSide j i

private theorem seed_phase_match : ∀ u, (seedAngles u).val.angle = -horizontalTheta u := by
  decide +kernel

private theorem fine_seed_cis (u : Fin 4) : (seedCisBox u).Mem (cis (horizontalTheta u:ℝ)) := by
  let w := (seedAngles u).val
  have t := w.sound (seedAngles u).property
  have a : w.angle = -horizontalTheta u := seed_phase_match u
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

private theorem one_mem : oneBox.Mem 1 := by simp [oneBox,boxOf,CBox.Mem,RBall.Mem]
private theorem exact_seed : InBox exactEBox (E (rationalPoint horizontalTheta)) := by
  have e : oneBox.Mem (cis 0) := by simpa [cis] using one_mem
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact e | exact fine_seed_cis _

private theorem exact_side (c : Side) (t : AngleTable) (p : Fin 6→ℚ)
    (hm : entryAnglesMatch t p=true) (z : Space) (hz : z∈closedBall (rationalPoint p) c.ε) :
    InBox (sideBoxes c t) (B z) := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact one_mem | exact phase_mem c t p hm z hz _

private theorem exact_horizontal (h : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε) :
    InBox exactBBox (B h) :=
  exact_side horizontal horizontalSide _ (by decide +kernel) h hh
private theorem exact_vertical (v : Space) (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    InBox exactCBox (C v) :=
  fun i j => exact_side vertical verticalSide _ (by decide +kernel) v hv j i

theorem residual : ∀ i j, mag (zeroBox-abox exactCBox (adjBox exactEBox) i j-abox dFine (adjBox exactBBox) i j) ≤ 1/2^75 := by
  decide +kernel
theorem inverse_defect : ∀ i j, mag (identityBox i j-abox (adjBox exactBBox) yBox i j) ≤ 1/24 := by
  decide +kernel
theorem fine_e_contains : ∀ i j, containsRect (exactEBox i j) (fineBox (top i) (top j)) := by decide +kernel
theorem fine_b_contains : ∀ i j, containsRect (exactBBox i j) (fineBox (top i) (bottom j)) := by decide +kernel
theorem fine_c_contains : ∀ i j, containsRect (exactCBox i j) (fineBox (bottom i) (top j)) := by decide +kernel

theorem fineD (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    ∀ i j, ‖actualD h v i j-dMid i j‖ ≤ 4*((1:ℝ)/2^75) := by
  have nz : (B h).det ≠ 0 := (orientation_in_ball horizontal horizontalSide horizontalCenter true (by decide +kernel) (by decide +kernel) h hh).1
  have nzs : IsUnit ((B h)ᴴ).det := by
    rw [Matrix.det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr (by simpa only [ne_eq,star_eq_zero] using nz)
  have he := exact_seed
  have hb := exact_horizontal h hh
  have hc := exact_vertical v hv
  have hd : InBox dFine dMid := fun i j => point_mem _ _
  apply solution_near (B h)ᴴ (-(C v*(E (rationalPoint horizontalTheta))ᴴ))
    (actualD h v) dMid yValue (forced_equation _ _ _ nzs) (1/2^75) (by norm_num)
  · intro i j
    have hh := CBox.sub_mem (CBox.sub_mem zero_mem (product_mem hc (adj_mem he) i j)) (product_mem hd (adj_mem hb) i j)
    have val := (mag_bound hh).trans ((Rat.cast_le (K:=ℝ)).mpr (residual i j))
    simpa using val
  · intro i j
    exact (mag_bound (y_value_mem i j)).trans (by exact_mod_cast inverse_size i j)
  · intro i j
    have hh := CBox.sub_mem (identity_mem i j) (product_mem (adj_mem hb) y_value_mem i j)
    have val := (mag_bound hh).trans ((Rat.cast_le (K:=ℝ)).mpr (inverse_defect i j))
    simpa only [Matrix.sub_apply,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using val

/-- Bind the small box to the same actual H in the earlier center theorem, not
to a replacement approximate matrix. -/
theorem actual_fine (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    ∀ i j, (fineBox i j).Mem (actualH h v i j) := by
  have a (i j) := rect_mem (exact_seed i j) (fine_e_contains i j)
  have b (i j) := rect_mem (exact_horizontal h hh i j) (fine_b_contains i j)
  have c (i j) := rect_mem (exact_vertical v hv i j) (fine_c_contains i j)
  have d (i j) : (fineBox (bottom i) (bottom j)).Mem (actualD h v i j) := by
    have hnorm := (fineD h v hh hv i j).trans (show 4*((1:ℝ)/2^75)≤1/2^70 by norm_num)
    constructor
    · simpa only [fineBox,boxOf,RBall.Mem,dMid,point,Complex.sub_re,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using
        (Complex.abs_re_le_norm (actualD h v i j-dMid i j)).trans hnorm
    · simpa only [fineBox,boxOf,RBall.Mem,dMid,point,Complex.sub_im,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using
        (Complex.abs_im_le_norm (actualD h v i j-dMid i j)).trans hnorm
  intro i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective j
  simp only [actualH,ForcedCompletion.Seed0.joinBlocks,ForcedCompletion.Seed0.splitIndices,
    Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rcases i with i|i <;> rcases j with j|j
  · exact a i j
  · exact b i j
  · exact c i j
  · exact d i j

#print axioms actual_fine
run_cmd do
  for decl in [``fineD,``actual_fine] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed3.Fine
