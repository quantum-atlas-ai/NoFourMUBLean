module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstCubicSource
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstCubicOperator
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasQuadraticResidualFrames
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The cubic coefficient matrix is the actual fixed inverse applied to the source midpoint tensor
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubicData
open StoredJacobian
open ForcedCompletion.Seed0 (centerValue centerRe centerIm rat)
open NormalGram (lift)
open FirstTangent (uDen)
open QuadraticProposal (uDiff hDiff rowDifference physicalFirst physicalHessian first_difference hessian_difference)
open InverseProposal (wNum wScale wq)

noncomputable def midpointProduct (i : Fin 30) (k : Fin 6) : ℂ :=
  let p := rows (rowIndex i)
  centerValue p.1 k * star (centerValue p.2 k)

noncomputable def realColumn (i : Fin 30) (k : Fin 6) (j : Fin 64) : ℝ :=
  let a := firstIndex j
  let b := middleIndex j
  let c := lastIndex j
  let U := rowDifference physicalFirst i k
  let H := rowDifference physicalHessian i k
  let R := -(H (pairIndex a b)*U c + H (pairIndex b c)*U a + H (pairIndex a c)*U b)
  let I := -(U a*U b*U c)
  let z := midpointProduct i k
  if isImag i then z.im*R+z.re*I else z.re*R-z.im*I

private theorem midpoint_parts (i : Fin 30) (k : Fin 6) :
    let row := rows (rowIndex i)
    (midpointProduct i k).re =
      ((centerRe row.1 k:ℝ)*centerRe row.2 k + (centerIm row.1 k:ℝ)*centerIm row.2 k)/2^62 ∧
    (midpointProduct i k).im =
      ((centerIm row.1 k:ℝ)*centerRe row.2 k - (centerRe row.1 k:ℝ)*centerIm row.2 k)/2^62 := by
  dsimp only
  simp only [midpointProduct,centerValue,ForcedCompletion.point,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,rat,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
  constructor <;> ring

def rawScale : ℤ := 2^62*uDen^3

set_option maxHeartbeats 1500000 in
theorem actual_column_term (i : Fin 30) (k : Fin 6) (j : Fin 64) :
    realColumn i k j = (sourceTerm i k j:ℝ)/(rawScale:ℝ) := by
  obtain ⟨re,im⟩ := midpoint_parts i k
  have nz : (uDen:ℝ) ≠ 0 := by norm_num [uDen]
  dsimp only [realColumn,sourceTerm]
  simp only [← first_difference,← hessian_difference,re,im,Int.cast_ite,Int.cast_mul,
    Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_pow,Int.cast_ofNat,rawScale]
  split
  all_goals field_simp
  all_goals ring

theorem real_raw_columns (i : Fin 30) (j : Fin 64) :
    (∑ k, realColumn i k j) = (rawNumerator i j:ℝ)/(rawScale:ℝ) := by
  simp only [actual_column_term,source_raw_coefficients,Int.cast_sum,Finset.sum_div]

/-- Ordered coefficients of the genuine fixed-center proposal. The table bound applies after
the same 21-by-30 dyadic normal projection that the original finite source provides. -/
theorem projected_source_tensor :
    (lift wq * (fun (i:Fin 30) (j:Fin 64) => ∑ k, realColumn i k j)) = reference := by
  ext i j
  have cs : (rawScale:ℝ)*(wScale:ℝ)=216*(scale:ℝ) := by
    exact_mod_cast combined_scale
  have c : (216:ℝ)*(numerator i j:ℝ)=∑ k, (wNum i k:ℝ)*(rawNumerator k j:ℝ) := by
    exact_mod_cast projected_coefficients i j
  have s0 : (scale:ℝ)≠0 := by norm_num [scale]
  have W (k : Fin 30) : lift wq i k=(wNum i k:ℝ)/(wScale:ℝ) := by
    change (((wNum i k:ℚ)/(wScale:ℚ):ℚ):ℝ)=_
    simp only [Rat.cast_div,Rat.cast_intCast]
  simp only [Matrix.mul_apply,real_raw_columns,W,reference]
  calc
    _ = (∑ k, (wNum i k:ℝ)*(rawNumerator k j:ℝ))/((rawScale:ℝ)*wScale) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [←c,cs]; field_simp

#print axioms projected_source_tensor
run_cmd do
  for n in [``actual_column_term,``real_raw_columns,``projected_source_tensor] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{n} uses {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubicData
