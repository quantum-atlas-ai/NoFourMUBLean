module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasAffinePhases
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStrictPolynomial
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterEllipsoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strictness on the entire first published seed ellipsoid
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Affine.Seed0

open QatlibOpenQuestions.MUB6.SeedSide
open QatlibOpenQuestions.MUB6.SeedAtlas.Trig
open QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Seed0
open QatlibOpenQuestions.MUB6.SeedAtlas.Center.Seed0
open QatlibOpenQuestions.MUB6.SeedAtlas.Neighborhood.Seed0

def baseC (i : I) : ℚ := (![981808639817,-567663331659,-615241718218,-282185679602] i : ℚ)/2^40
def baseS (i : I) : ℚ := (![-494952133438,-941639082401,-911264751749,1062683895541] i : ℚ)/2^40
def baseWitness : I → Checked := ![horizontalSeed 0 1,horizontalSeed 0 2,horizontalSeed 1 1,horizontalSeed 1 2]

private theorem baseMatches : ∀ j, (baseWitness j).val.angle = -horizontalTheta j ∧
    |(baseWitness j).val.endpoint.C D - baseC j| + error ≤ baseError ∧
    |-(baseWitness j).val.endpoint.S D - baseS j| + error ≤ baseError ∧
    |baseC j|≤2 ∧ |baseS j|≤2 := by decide +kernel

private theorem base_cert (j : I) :
    |Real.cos (horizontalTheta j:ℝ)-(baseC j:ℝ)| ≤ (baseError:ℝ) ∧
    |Real.sin (horizontalTheta j:ℝ)-(baseS j:ℝ)| ≤ (baseError:ℝ) := by
  obtain ⟨ha,hc,hs,_,_⟩ := baseMatches j
  have val := (baseWitness j).val.sound (baseWitness j).property
  rw [ha] at val
  simp only [Rat.cast_neg,Real.cos_neg,Real.sin_neg] at val
  have rc := (Rat.cast_le (K:=ℝ)).mpr hc
  have rs := (Rat.cast_le (K:=ℝ)).mpr hs
  push_cast at rc rs
  have sn : |Real.sin (horizontalTheta j:ℝ)-(-((baseWitness j).val.endpoint.S D:ℝ))| ≤ (error:ℝ) := by
    rw [show Real.sin (horizontalTheta j:ℝ)-(-((baseWitness j).val.endpoint.S D:ℝ)) =
        -(-Real.sin (horizontalTheta j:ℝ)-((baseWitness j).val.endpoint.S D:ℝ)) by ring,abs_neg]
    exact val.2
  constructor
  · have h := abs_sub_le (Real.cos (horizontalTheta j:ℝ)) ((baseWitness j).val.endpoint.C D:ℝ) (baseC j:ℝ)
    linarith only [h,rc,val.1]
  · have h := abs_sub_le (Real.sin (horizontalTheta j:ℝ)) (-((baseWitness j).val.endpoint.S D:ℝ)) (baseS j:ℝ)
    linarith only [h,rs,sn]

/-- Exactly four equally sized cells along each of the four original frame coordinates. -/
def tag (j : Fin 4) : ℚ := (j.val:ℚ)*2-3
def slopes (i j : I) : ℚ := originalFrame i j*originalRadius/4
def shift (cell : I→Fin 4) (i : I) : ℚ := ∑ j, slopes i j * tag (cell j)
def cellForms (cell : I→Fin 4) (i : I) (imag : Bool) : Form :=
  if imag then sinForm (baseC i) (baseS i) (shift cell i) (slopes i)
  else cosForm (baseC i) (baseS i) (shift cell i) (slopes i)

def cellSum (cell : I→Fin 4) : Form :=
  polynomial Form.const fun i => (cellForms cell i false,cellForms cell i true)

def cellPasses (cell : I→Fin 4) : Bool :=
  decide ((∀ i, |shift cell i|≤1 ∧ coordRadius (slopes i)≤1) ∧
    (19:ℚ)<(cellSum cell).c-(cellSum cell).l1-(cellSum cell).e)

private theorem split_coord (t : ℝ) (ht : |t|≤1) :
    ∃ j : Fin 4, ∃ u : ℝ, |u|≤1 ∧ t = ((tag j:ℝ)+u)/4 := by
  obtain ⟨lo,hi⟩ := abs_le.mp ht
  by_cases h1 : t ≤ -1/2
  · refine ⟨0,4*t+3,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    norm_num [tag]
  by_cases h2 : t ≤ 0
  · refine ⟨1,4*t+1,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    norm_num [tag]
  by_cases h3 : t ≤ 1/2
  · refine ⟨2,4*t-1,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    norm_num [tag]
  · refine ⟨3,4*t-3,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    norm_num [tag]

noncomputable def sourcePhase (w : I→ℝ) (j : I) : ℂ := Complex.exp ((physicalSeed w j:ℂ)*Complex.I)

set_option maxHeartbeats 1200000 in
private theorem cell_sound (cell : I→Fin 4) (pass : cellPasses cell=true) (w u : I→ℝ)
    (hu : ∀ k, |u k|≤1)
    (hw : ∀ k, w k = (originalRadius:ℝ)*((tag (cell k):ℝ)+u k)/4) :
    (19:ℝ) < strictR (sourcePhase w) := by
  simp only [cellPasses,decide_eq_true_eq] at pass
  have phase_decomp (i : I) : physicalSeed w i = (horizontalTheta i:ℝ) + (shift cell i:ℝ) +
      perturb (slopes i) u := by
    simp only [physicalSeed,rationalPoint,shift,perturb,Rat.cast_sum,Rat.cast_mul,
      add_assoc,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hw]
    simp only [slopes,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
    ring
  have hphase (i : I) (v : Bool) :
      (cellForms cell i v).Mem u (parts (sourcePhase w) i v) := by
    have hb := base_cert i
    have hm := baseMatches i
    have q := phase_forms_mem (horizontalTheta i:ℝ) (baseC i) (baseS i) (shift cell i) (slopes i) u
      hb.1 hb.2 hm.2.2.2.1 hm.2.2.2.2 (pass.1 i).1 (pass.1 i).2 hu
    cases v
    · simpa [parts,sourcePhase,cellForms,Complex.exp_re,phase_decomp] using q.1
    · simpa [parts,sourcePhase,cellForms,Complex.exp_im,phase_decomp] using q.2
  have h := strictExpr.encloses (cellForms cell) (parts (sourcePhase w)) u hu hphase
  rw [strictExpr_real,strictExpr_forms] at h
  exact Form.strict_lower (a:=cellSum cell) (b:=19) hu h pass.2

section
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

private theorem window00 : ∀ c d : Fin 4, cellPasses ![0,0,c,d] = true := by decide +kernel
private theorem window01 : ∀ c d : Fin 4, cellPasses ![0,1,c,d] = true := by decide +kernel
private theorem window02 : ∀ c d : Fin 4, cellPasses ![0,2,c,d] = true := by decide +kernel
private theorem window03 : ∀ c d : Fin 4, cellPasses ![0,3,c,d] = true := by decide +kernel
private theorem window10 : ∀ c d : Fin 4, cellPasses ![1,0,c,d] = true := by decide +kernel
private theorem window11 : ∀ c d : Fin 4, cellPasses ![1,1,c,d] = true := by decide +kernel
private theorem window12 : ∀ c d : Fin 4, cellPasses ![1,2,c,d] = true := by decide +kernel
private theorem window13 : ∀ c d : Fin 4, cellPasses ![1,3,c,d] = true := by decide +kernel
private theorem window20 : ∀ c d : Fin 4, cellPasses ![2,0,c,d] = true := by decide +kernel
private theorem window21 : ∀ c d : Fin 4, cellPasses ![2,1,c,d] = true := by decide +kernel
private theorem window22 : ∀ c d : Fin 4, cellPasses ![2,2,c,d] = true := by decide +kernel
private theorem window23 : ∀ c d : Fin 4, cellPasses ![2,3,c,d] = true := by decide +kernel
private theorem window30 : ∀ c d : Fin 4, cellPasses ![3,0,c,d] = true := by decide +kernel
private theorem window31 : ∀ c d : Fin 4, cellPasses ![3,1,c,d] = true := by decide +kernel
private theorem window32 : ∀ c d : Fin 4, cellPasses ![3,2,c,d] = true := by decide +kernel
private theorem window33 : ∀ c d : Fin 4, cellPasses ![3,3,c,d] = true := by decide +kernel

/-- All 256 cells, with each of the sixteen windows reduced independently. -/
private theorem checked_cells (a b c d : Fin 4) : cellPasses ![a,b,c,d]=true := by
  fin_cases a <;> fin_cases b
  · exact window00 c d
  · exact window01 c d
  · exact window02 c d
  · exact window03 c d
  · exact window10 c d
  · exact window11 c d
  · exact window12 c d
  · exact window13 c d
  · exact window20 c d
  · exact window21 c d
  · exact window22 c d
  · exact window23 c d
  · exact window30 c d
  · exact window31 c d
  · exact window32 c d
  · exact window33 c d
end

theorem full_source_cube (w : Fin 4 → ℝ) (hw : ∀ k, |w k|≤(originalRadius:ℝ)) :
    19 < strictR (sourcePhase w) := by
  have rp : (0:ℝ) < originalRadius := by exact_mod_cast (show (0:ℚ)<originalRadius by decide +kernel)
  have part (k : I) : ∃ j : Fin 4, ∃ u : ℝ, |u|≤1 ∧ w k=(originalRadius:ℝ)*((tag j:ℝ)+u)/4 := by
    have h : |w k/(originalRadius:ℝ)|≤1 := by
      rw [abs_div,abs_of_pos rp]; exact (div_le_one rp).mpr (hw k)
    obtain ⟨j,u,hu,eq⟩ := split_coord _ h
    refine ⟨j,u,hu,?_⟩
    have t := (div_eq_iff rp.ne').mp eq
    calc _ = _ := t
         _ = _ := by ring
  choose j u hu eq using part
  apply cell_sound j _ w u hu eq
  have jj : j = ![j 0,j 1,j 2,j 3] := by funext k; fin_cases k <;> rfl
  rw [jj]
  exact checked_cells _ _ _ _

theorem full_source_ellipsoid (w : Fin 4 → ℝ) (hw : Real.sqrt (∑ j, w j^2) ≤ (originalRadius:ℝ)) :
    19 < strictR (sourcePhase w) := by
  apply full_source_cube w
  intro i
  apply le_trans _ hw
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f:=fun k => w k^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end QatlibOpenQuestions.MUB6.SeedAtlas.Affine.Seed0
