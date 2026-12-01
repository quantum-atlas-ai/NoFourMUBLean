module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalInverse
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGramVariation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasWholeBallScalarData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Global derivatives after the first actual center's canonical Gram left inverse
oq_supports: mub6
-/

@[expose] public section

open Matrix Metric

namespace QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram

open QatlibOpenQuestions.MUB6.SeedSide
open NormalGram Center.Seed0 StoredJacobian
open ForcedCompletion.Seed0 (actualH)

def pack (z : P→ℂ) (i : K) : ℝ := if isImag i then (z (rowIndex i)).im else (z (rowIndex i)).re

private theorem low_index (i : P) : rowIndex (Fin.castAdd 15 i) = i := by
  ext; exact Nat.mod_eq_of_lt i.isLt
private theorem high_index (i : P) : rowIndex (Fin.natAdd 15 i) = i := by
  ext
  change (15+i.val)%15=i.val
  simp [Nat.mod_eq_of_lt i.isLt]

theorem pack_length (z : P→ℂ) :
    NormalGram.Seed0.length (pack z) = Real.sqrt (∑ p, ‖z p‖^2) := by
  have left (p : P) : pack z (Fin.castAdd 15 p) = (z p).re := by
    have b : isImag (Fin.castAdd 15 p)=false := ite_eq_left p.isLt
    simp only [pack,b,Bool.false_eq_true,ite_false,low_index]
  have right (p : P) : pack z (Fin.natAdd 15 p) = (z p).im := by
    have ge : ¬ (Fin.natAdd 15 p).val < 15 := by change ¬15+p.val<15; omega
    have b : isImag (Fin.natAdd 15 p)=true := ite_eq_right ge
    simp only [pack,b,ite_true,high_index]
  unfold NormalGram.Seed0.length NormalGram.Seed0.energy
  congr 1
  rw [Fin.sum_univ_add (a:=15) (b:=15) (fun i => pack z i ^2)]
  simp only [left,right]
  exact (GramVariation.output_energy z).symm

/-- The analytic estimate can use the independently certified upper bound 8 on W times
the source third derivative. The first record's original tau and n still pass the final scalar tests. -/
def relaxedWholeBall : WholeBall.Bounds := { WholeBall.Seed0.source with l3 := 8 }

theorem relaxed_wholeball_passes : relaxedWholeBall.passes = true := by decide +kernel

theorem projected_second (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (q u w : GramVariation.Phase) :
    let z := GramVariation.bilinear (fun p k => -GramVariation.phasor q p k) u w
    NormalGram.Seed0.length (NormalGram.Seed0.canonicalLeft (normalJac (actualH h v))*ᵥpack z) ≤
      6*Real.sqrt (GramVariation.energy u)*Real.sqrt (GramVariation.energy w) := by
  let z := GramVariation.bilinear (fun p k => -GramVariation.phasor q p k) u w
  have b := physical_inverse_norm h v hh hv (pack z)
  rw [pack_length] at b
  have coeff : (8/5)*(2*Real.sqrt 3) ≤ (6:ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  change NormalGram.Seed0.length (NormalGram.Seed0.canonicalLeft (normalJac (actualH h v))*ᵥpack z) ≤ _
  apply b.trans
  apply (mul_le_mul_of_nonneg_left (GramVariation.gram_d2_norm q u w) (by norm_num : (0:ℝ)≤8/5)).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coeff (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

theorem projected_third (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (q u w t : GramVariation.Phase) :
    let z := GramVariation.trilinear (fun p k => -Complex.I*GramVariation.phasor q p k) u w t
    NormalGram.Seed0.length (NormalGram.Seed0.canonicalLeft (normalJac (actualH h v))*ᵥpack z) ≤
      8*Real.sqrt (GramVariation.energy u)*Real.sqrt (GramVariation.energy w)*Real.sqrt (GramVariation.energy t) := by
  let z := GramVariation.trilinear (fun p k => -Complex.I*GramVariation.phasor q p k) u w t
  have b := physical_inverse_norm h v hh hv (pack z)
  rw [pack_length] at b
  have g := GramVariation.gram_d3_norm q u w t
  have coeff : (8/5)*(2*Real.sqrt 6) ≤ (8:ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
  change NormalGram.Seed0.length (NormalGram.Seed0.canonicalLeft (normalJac (actualH h v))*ᵥpack z) ≤ _
  apply b.trans
  apply (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ)≤8/5)).trans
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    coeff (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram
