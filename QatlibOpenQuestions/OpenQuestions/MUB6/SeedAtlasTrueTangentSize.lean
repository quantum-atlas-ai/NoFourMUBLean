module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstTangentSize
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# The true first tangent obeys the actual calibrated operator bound
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0 NormalBasis
open ForcedCompletion.Seed0 (actualH)
open NormalGram.Seed0 (length length_nonneg length_add square_length energy)

/-- The Frobenius norm of a phase frame bounds its value on each real Euclidean direction. -/
theorem frame_directions (A : Matrix Cell Param ℝ) (x : Param → ℝ) :
    length (A *ᵥ x) ≤ magnitude A * length x := by
  have hM : 0 ≤ magnitude A := Real.sqrt_nonneg _
  have a0 : 0 ≤ ∑ j, ∑ p, (A p j)^2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (length_nonneg _) (mul_nonneg hM (length_nonneg x))).mp
  rw [mul_pow,square_length,square_length]
  change (∑ p, (∑ j, A p j*x j)^2) ≤ _*∑ j, (x j)^2
  calc
    _ ≤ ∑ p, (∑ j, (A p j)^2) * (∑ l, (x l)^2) :=
      Finset.sum_le_sum (fun p _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A p) x)
    _ = (∑ j, ∑ p, (A p j)^2) * (∑ l, (x l)^2) := by
      rw [← Finset.sum_mul, Finset.sum_comm (f := fun p j => (A p j)^2)]
    _ = _ := by simp only [magnitude,Real.sq_sqrt a0]

/-- The same signed local roots that enter the physical center control the true tangent.
The estimate holds even on the entire certified pair of center tubes. -/
theorem actual_tangent_operator (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε) (x : Param → ℝ) :
    length (tangent (actualH h v) *ᵥ x) ≤ (1000222/10^6:ℝ)*length x := by
  let A := tangent (actualH h v)
  have gap := true_tangent_proposal_error h v hh hv
  have g := (frame_directions (A-proposalFrame) x).trans (mul_le_mul_of_nonneg_right gap (length_nonneg x))
  have base : length (proposalFrame *ᵥ x) ≤ (1000001/10^6:ℝ)*length x := proposal_operator x
  have add := length_add ((A-proposalFrame)*ᵥ x) (proposalFrame*ᵥx)
  have eq : (A-proposalFrame)*ᵥx+proposalFrame*ᵥx = A*ᵥx := by rw [← Matrix.add_mulVec,sub_add_cancel]
  rw [eq] at add
  change length (A*ᵥx) ≤ _
  calc
    _ ≤ length ((A-proposalFrame)*ᵥx)+length (proposalFrame*ᵥx) := add
    _ ≤ (221/10^6:ℝ)*length x + (1000001/10^6:ℝ)*length x := add_le_add g base
    _ = _ := by ring

#print axioms actual_tangent_operator
run_cmd do
  for n in [``frame_directions,``actual_tangent_operator] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent
