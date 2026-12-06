module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericStrictCube
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003SourceData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceEnclosure
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
namespace QatlibOpenQuestions.MUB6.SeedAtlas.Affine.Seed3
open QatlibOpenQuestions.MUB6.SeedSide
open QatlibOpenQuestions.MUB6.SeedAtlas.Trig
open QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record0003
open GenericStrictCube
open Metric PhysicalNormalMap SourceChartCoordinates

def baseC (i : I) : ℚ := (![1023499494429, -585638965993, -565251498983, -350641782717] i : ℚ)/1099511627776
def baseS (i : I) : ℚ := (![-401714580914, -930565860713, -943088841262, 1042101799167] i : ℚ)/1099511627776
def baseWitness : I → Checked := ![horizontalSeed 0 1,horizontalSeed 0 2,horizontalSeed 1 1,horizontalSeed 1 2]

private theorem baseMatches : ∀ j, (baseWitness j).val.angle = -horizontalTheta j ∧
    |(baseWitness j).val.endpoint.C D - baseC j| + error ≤ baseError ∧
    |-(baseWitness j).val.endpoint.S D - baseS j| + error ≤ baseError ∧
    |baseC j|≤2 ∧ |baseS j|≤2 := by decide +kernel

theorem base_cert (j : I) :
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

def input : Input where
  theta := SourceData.Seed3.theta
  frame := SourceData.Seed3.frame
  radius := SourceData.Seed3.radius
  lower := 0
  baseC := baseC
  baseS := baseS

theorem base_ok : BaseOK input := by
  intro i
  have b := base_cert i
  have h := baseMatches i
  change |Real.cos (SourceData.Seed3.theta i:ℝ)-(baseC i:ℝ)| ≤ (baseError:ℝ) ∧
    |Real.sin (SourceData.Seed3.theta i:ℝ)-(baseS i:ℝ)| ≤ (baseError:ℝ) ∧
    |baseC i| ≤ 2 ∧ |baseS i| ≤ 2
  rw [SourceData.Seed3.theta_matches]
  exact ⟨b.1,b.2,h.2.2.2.1,h.2.2.2.2⟩

private theorem window00 : ∀ c d : Fin 4, cellPasses input ![0,0,c,d] = true := by decide +kernel
private theorem window01 : ∀ c d : Fin 4, cellPasses input ![0,1,c,d] = true := by decide +kernel
private theorem window02 : ∀ c d : Fin 4, cellPasses input ![0,2,c,d] = true := by decide +kernel
private theorem window03 : ∀ c d : Fin 4, cellPasses input ![0,3,c,d] = true := by decide +kernel
private theorem window10 : ∀ c d : Fin 4, cellPasses input ![1,0,c,d] = true := by decide +kernel
private theorem window11 : ∀ c d : Fin 4, cellPasses input ![1,1,c,d] = true := by decide +kernel
private theorem window12 : ∀ c d : Fin 4, cellPasses input ![1,2,c,d] = true := by decide +kernel
private theorem window13 : ∀ c d : Fin 4, cellPasses input ![1,3,c,d] = true := by decide +kernel
private theorem window20 : ∀ c d : Fin 4, cellPasses input ![2,0,c,d] = true := by decide +kernel
private theorem window21 : ∀ c d : Fin 4, cellPasses input ![2,1,c,d] = true := by decide +kernel
private theorem window22 : ∀ c d : Fin 4, cellPasses input ![2,2,c,d] = true := by decide +kernel
private theorem window23 : ∀ c d : Fin 4, cellPasses input ![2,3,c,d] = true := by decide +kernel
private theorem window30 : ∀ c d : Fin 4, cellPasses input ![3,0,c,d] = true := by decide +kernel
private theorem window31 : ∀ c d : Fin 4, cellPasses input ![3,1,c,d] = true := by decide +kernel
private theorem window32 : ∀ c d : Fin 4, cellPasses input ![3,2,c,d] = true := by decide +kernel
private theorem window33 : ∀ c d : Fin 4, cellPasses input ![3,3,c,d] = true := by decide +kernel

theorem checked_cells (a b c d : Fin 4) : cellPasses input ![a,b,c,d]=true := by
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
theorem cells : ∀ cell, cellPasses input cell = true := by
  intro j
  have jj : j = ![j 0,j 1,j 2,j 3] := by funext k; fin_cases k <;> rfl
  rw [jj]
  exact checked_cells _ _ _ _

theorem whole_strict (w : Fin 4 → ℝ)
    (hw : Real.sqrt (∑ j, w j^2) ≤ (SourceData.Seed3.radius:ℝ)) :
    0 < strictR (GenericStrictCube.sourcePhase input w) := by
  simpa only [input, Rat.cast_zero] using full_source_ellipsoid input base_ok SourceData.Seed3.radius_pos cells w hw

/-- Strictness on the actual source parameter closed ball, ready for the
generic continuous physical phase consumer. -/
theorem strict_at (p : Parameters) (hp : p ∈ closedBall 0 (SourceData.Seed3.radius:ℝ)) :
    0 < strictR (SpecifiedSides.params (SourceEnclosure.sourceAngles
      (rationalPoint SourceData.Seed3.theta) (fun i j => (SourceData.Seed3.frame i j:ℝ)) p)) := by
  have norm : Real.sqrt (∑ i, (p i)^2) ≤ (SourceData.Seed3.radius:ℝ) := by
    change dist p 0 ≤ _ at hp
    rw [dist_zero_right,EuclideanSpace.norm_eq] at hp
    simpa only [Real.norm_eq_abs,sq_abs] using hp
  have h := whole_strict (fun i => p i) norm
  exact h

#print axioms strict_at
run_cmd do
  for ax in ← Lean.collectAxioms ``strict_at do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.Affine.Seed3
