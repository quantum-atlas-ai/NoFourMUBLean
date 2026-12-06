module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003JacobianMassRational
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericJacobianMass
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003CenterGauge
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003ReferenceLowerDefect
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003LeftReferenceBinding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed3.JacobianMass
open QatlibOpenQuestions.MUB6.SeedSide
open Orientation Center Trig.Record0003 NormalGram NormalBasis StoredJacobian
open ExactCenterGram
open NormalGram.Seed0 (Op canonicalLeft length)
open ForcedCompletion.Seed3 (actualH all_entries centerBox)

theorem weight_bounds (m : H6) (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j)) :
    ∀ i k, |weighted m i k-(midpoint i k:ℝ)| ≤ (radius i k:ℝ) := by
  intro i k
  have mem := component_mem (isImag i) (CBox.mul_mem (box (rows (rowIndex i)).1 k)
    (CBox.conj_mem (box (rows (rowIndex i)).2 k)))
  change |weighted m i k-((rawBox i k).m:ℝ)| ≤ ((rawBox i k).r:ℝ) at mem
  rw [(source_raw_binding i k).1,(source_raw_binding i k).2] at mem
  exact mem

theorem physical_box (m : H6) (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j)) :
    ∀ i j, |lift NormalGram.Seed3.reference i j-normalJac m i j|≤1/4096 := by
  intro i j
  have e := GenericJacobianMass.physical_entry_error_at m NormalGram.Seed3.reference midpoint radius delta
    (weight_bounds m box) rational_entry i j
  have h : (delta i j:ℝ) ≤ (((1/4096):ℚ):ℝ) := (Rat.cast_le (K:=ℝ)).mpr (delta_le i j)
  exact e.trans (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h)

theorem physical_error (m : H6) (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j)) :
    Op (normalJac m-lift NormalGram.Seed3.reference) (((967/500000):ℚ):ℝ) :=
  GenericJacobianMass.physical_op_error m NormalGram.Seed3.reference midpoint radius delta (967/500000)
    (weight_bounds m box) rational_entry (by norm_num) rational_mass

local notation "LR" => QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftBinding.reference
theorem reference_agrees : lift NormalGram.Seed3.reference = LR := by
  ext i j
  have num : ∀ a : K, ∀ b : N, refNum a b =
      (QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftBinding.refRows a).getD b.val 0 := by
    intro a; fin_cases a <;> decide +kernel
  change ((NormalGram.Seed3.reference i j:ℚ):ℝ) =
    ((QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftBinding.refRows i).getD j.val 0:ℝ)/4096
  rw [ref_binding,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat,num]

theorem true_inverse_norm (m : H6) (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j)) :
    Op (canonicalLeft (normalJac m)) (((141/100):ℚ):ℝ) := by
  have b := physical_box m box
  have unit : IsUnit ((normalJac m)ᵀ*(normalJac m)).det := isUnit_iff_ne_zero.mpr
    (NormalGram.Seed3.enclosed_gram _ (fun i j => (b i j).trans (by norm_num))).2.1
  intro x
  simpa only [Rat.cast_div,Rat.cast_ofNat] using NormalGram.GenericLowerDefect.inverse_bound_of_expands (lift NormalGram.Seed3.reference)
    (normalJac m) (18/25) (1/4096) (141/100) (by norm_num) (by norm_num)
    NormalGram.Seed3.reference_expands b unit (by norm_num) x

theorem true_left_error (m : H6) (box : ∀ i j, (centerBox (1/2^18) i j).Mem (m i j)) :
    Op (QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.W0-canonicalLeft (normalJac m))
      (((11613416493/1562500000000):ℚ):ℝ) := by
  have b := physical_box m box
  have unit : IsUnit ((normalJac m)ᵀ*(normalJac m)).det := isUnit_iff_ne_zero.mpr
    (NormalGram.Seed3.enclosed_gram _ (fun i j => (b i j).trans (by norm_num))).2.1
  have h := physical_error m box
  rw [reference_agrees] at h
  exact QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftBinding.physical_left_error
    (normalJac m) unit (true_inverse_norm m box) h

theorem actual_left_error (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    Op (QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.W0-canonicalLeft (normalJac (actualH h v)))
      (((11613416493/1562500000000):ℚ):ℝ) :=
  true_left_error (actualH h v) (all_entries h v hh hv)

#print axioms actual_left_error
run_cmd do
  for decl in [``physical_box,``physical_error,``reference_agrees,``true_inverse_norm,``true_left_error,``actual_left_error] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed3.JacobianMass
