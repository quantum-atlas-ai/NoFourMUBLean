from pathlib import Path
import re,sys,shutil
from continue_proofs_dec03 import q,w,t,build,done
from survey_actual_four_center_gauge import rationals,entries,val,phase
from mpmath import mp
mp.dps=90
qa=t/'group00-geometry-qa';local=t/'four-center-rectangles';local.mkdir(exist_ok=True)
base=w/'QatlibOpenQuestions/OpenQuestions/MUB6'
def text(name):return (base/(name+'.lean')).read_text()
def section(s,a,b):return s[s.index(a):s.index(b)]
old=text('SeedAtlasActualCenterBlocks');orig=text('SeedAtlasForcedCompletion')
ns='MUB6Joint.PilotBox'
core='''import QatlibOpenQuestions.OpenQuestions.MUB6.FourierPilotPhysicalCenters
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
  yr : MatI
  yi : MatI

def dyadic (a : ℤ) : ℚ := (a:ℚ)/2^44

def box (s : Tables) (e : ℚ) (i j : Fin 6) : CBox := boxOf (dyadic (s.re i j)) (dyadic (s.im i j)) e
def input (s : Tables) (row col : Fin 3 → Fin 6) : BoxMat := fun i j => box s (1/2^36) (row i) (col j)
def output (s : Tables) : BoxMat := fun i j => box s 0 (bottom i) (bottom j)
def inverseBox (s : Tables) : BoxMat := fun i j => boxOf (dyadic (s.yr i j)) (dyadic (s.yi i j)) 0
def dvalue (s : Tables) : Mat := fun i j => point (dyadic (s.re (bottom i) (bottom j))) (dyadic (s.im (bottom i) (bottom j)))
def yvalue (s : Tables) : Mat := fun i j => point (dyadic (s.yr i j)) (dyadic (s.yi i j))

'''.replace(' : MatI',' : Matrix (Fin 3) (Fin 3) ℤ')
core+=section(old,'def oneBox :=','private theorem phaseAnglesMatch').replace('def seedAngles :','def seedAngles (horizontalSeed : AngleTable) :').replace('def seedCisBox (u','def seedCisBox (horizontalSeed : AngleTable) (u').replace('(seedAngles u)','(seedAngles horizontalSeed u)')
core+=section(old,'private theorem original_seed_cis','def seedBoxes').replace('private theorem original_seed_cis (u','private theorem original_seed_cis (horizontalSeed : AngleTable) (horizontalTheta : Fin 4 → ℚ)\n    (phaseAnglesMatch : ∀ u, (seedAngles horizontalSeed u).val.angle = -horizontalTheta u) (u').replace('(seedCisBox u)','(seedCisBox horizontalSeed u)').replace('(seedAngles u)','(seedAngles horizontalSeed u)')
core+=section(old,'def seedBoxes :','private theorem seed_contains').replace('def seedBoxes :','def seedBoxes (horizontalSeed : AngleTable) :').replace('seedCisBox ','seedCisBox horizontalSeed ').replace('private theorem exact_seed_boxes : InBox seedBoxes','private theorem exact_seed_boxes (horizontalSeed : AngleTable) (horizontalTheta : Fin 4 → ℚ)\n    (phaseAnglesMatch : ∀ u, (seedAngles horizontalSeed u).val.angle = -horizontalTheta u) : InBox (seedBoxes horizontalSeed)').replace('exact original_seed_cis _','exact original_seed_cis horizontalSeed horizontalTheta phaseAnglesMatch _')
core+=section(orig,'theorem boxed_near','end QatlibOpenQuestions').replace('theorem boxed_near','private theorem precise_near').replace('2^20','2^28')
core+=section(old,'private theorem widen','theorem all_entries')
core+='''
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
'''
def put(name,s):
    f=local/(name+'.lean');f.write_text(s)
    dst=qa/'MUB6Joint/PilotBox'/f.name;dst.parent.mkdir(exist_ok=True,parents=True)
    if not dst.exists() or dst.read_bytes()!=f.read_bytes():dst.write_bytes(f.read_bytes())
put('Core',core)
for idx in (2346,2569,2598,2634):
    src=(base/'CenterAtlasBatch'/f'Record{idx}.lean').read_text()
    def read(name):return list(map(val,rationals(next(x for x in src.splitlines() if x.startswith('def '+name+' :')))))
    h,v,theta=map(read,['horizontalCenter','verticalCenter','horizontalTheta'])
    B=entries([1]*3+phase(h),3);C=entries([1]*3+phase(v),3).T;E=entries([1,1,1,1,*phase(theta[:2]),1,*phase(theta[2:])],3)
    Y=B.H**-1;H=mp.matrix(6);H[:3,:3]=E;H[:3,3:]=B;H[3:,:3]=C;H[3:,3:]=-C*E.H*Y
    def arr(A,im):
        return 'Matrix.of ![\n    '+',\n    '.join('!['+', '.join(str(int(mp.nint((A[i,j].imag if im else A[i,j].real)*2**44))) for j in range(A.cols))+']' for i in range(A.rows))+']'
    s=f'''import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record{idx}
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0
namespace {ns}.Seed{idx}
open Metric QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record{idx} PublishedFlat.Physical

/-- Dyadics for the completed physical center and its side inverse at released seed {idx}. -/
def tables : Tables where
  re := {arr(H,False)}
  im := {arr(H,True)}
  yr := {arr(Y,False)}
  yi := {arr(Y,True)}

private theorem checks : Checks tables horizontal vertical horizontalTheta horizontalCenter verticalCenter
    horizontalSide verticalSide horizontalSeed := by
  constructor <;> decide +kernel

/-- The four physical blocks lie in their explicit dyadic boxes at the original two side roots. -/
theorem physical (h v : Space) (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε) :
    ∀ i j, (box tables (1/2^26) i j).Mem (whole (rationalPoint horizontalTheta) h v i j) :=
  encloses checks h v hh hv

#print axioms physical
run_cmd do
  for ax in ← Lean.collectAxioms ``physical do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"

end {ns}.Seed{idx}
'''
    put(f'Seed{idx}',s)
build('fourier-original-rectangle-sound',qa,[ns+'.Core'],8)
for i in (2346,2569,2598,2634):
    build('fourier-original-rectangles-'+str(i),qa,[ns+'.Seed'+str(i)],8)
