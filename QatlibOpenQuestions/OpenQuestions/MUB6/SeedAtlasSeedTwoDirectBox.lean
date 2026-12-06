module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericJacobianBox
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoDirectBoxRational
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoReferenceLowerDefect
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed2.DirectBox
open QatlibOpenQuestions.MUB6.SeedSide
open Orientation Center Trig.Record0002 NormalGram NormalBasis StoredJacobian
open ExactCenterGram

theorem weight_bounds (m : H6) (box : ∀ i j, (_root_.QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed2.centerBox (1/2^18) i j).Mem (m i j)) :
    ∀ i k, |weighted m i k-(midpoint i k:ℝ)| ≤ (radius i k:ℝ) := by
  intro i k
  have mem := component_mem (isImag i) (CBox.mul_mem (box (rows (rowIndex i)).1 k)
    (CBox.conj_mem (box (rows (rowIndex i)).2 k)))
  change |weighted m i k-((ExactCenterGram.Seed2.rawBox i k).m:ℝ)| ≤
      ((ExactCenterGram.Seed2.rawBox i k).r:ℝ) at mem
  rw [(_root_.QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent.Seed2.source_raw_binding i k).1,(_root_.QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent.Seed2.source_raw_binding i k).2] at mem
  exact mem

theorem physical_box (m : H6) (box : ∀ i j, (_root_.QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed2.centerBox (1/2^18) i j).Mem (m i j)) :
    ∀ i j, |lift NormalGram.Seed2.reference i j-normalJac m i j|≤1/4096 := by
  have h : ∀ i j, |NormalGram.Seed2.reference i j-
      ∑ k, midpoint i k*GenericJacobianBox.d i k j|+
      ∑ k, radius i k*|GenericJacobianBox.d i k j| ≤ (1/4096:ℚ) := by
    intro i j
    exact rational_entry i j
  have t := GenericJacobianBox.physical_entry_error m NormalGram.Seed2.reference midpoint radius
    (1/4096) (weight_bounds m box) h
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using t

theorem physical_inverse_norm_tight (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (y : K→ℝ) :
    NormalGram.Seed0.length (NormalGram.Seed0.canonicalLeft (normalJac (_root_.QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed2.actualH h v))*ᵥy) ≤
      (131/100)*NormalGram.Seed0.length y := by
  let a := normalJac (_root_.QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed2.actualH h v)
  have box := physical_box _ (_root_.QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed2.all_entries h v hh hv)
  have unit : IsUnit (aᵀ*a).det := isUnit_iff_ne_zero.mpr
    (NormalGram.Seed2.enclosed_gram _ (fun i j => (box i j).trans (by norm_num))).2.1
  exact NormalGram.GenericLowerDefect.inverse_bound_of_expands (lift NormalGram.Seed2.reference)
    a (77/100) (1/4096) (131/100) (by norm_num) (by norm_num) NormalGram.Seed2.reference_expands box unit (by norm_num) y

#print axioms physical_box
#print axioms physical_inverse_norm_tight
run_cmd do
  for decl in [``physical_box,``physical_inverse_norm_tight] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed2.DirectBox
