module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericQuadratic
import Mathlib.Tactic.Abel
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericTangentOperator
open NormalGram.Seed0 (length length_add length_nonneg)
open FirstTangent (magnitude)

theorem tangent_operator_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (U U0 : Matrix m n ℝ) (c δ : ℝ) (hc : 0 ≤ c)
    (pos : (c^2 • (1:Matrix n n ℝ) - U0ᵀ*U0).PosSemidef)
    (gap : magnitude (U-U0) ≤ δ) (x : n → ℝ) :
    length (U*ᵥx) ≤ (c+δ)*length x := by
  have h1 := GenericQuadratic.spectral_upper U0 c hc pos x
  have h2 := (GenericQuadratic.matrix_directions (U-U0) x).trans
    (mul_le_mul_of_nonneg_right gap (length_nonneg x))
  have split : U*ᵥx = U0*ᵥx+(U-U0)*ᵥx := by
    rw [Matrix.sub_mulVec]; abel
  calc
    length (U*ᵥx) = length (U0*ᵥx+(U-U0)*ᵥx) := by rw [split]
    _ ≤ length (U0*ᵥx)+length ((U-U0)*ᵥx) := length_add _ _
    _ ≤ c*length x+δ*length x := add_le_add h1 h2
    _ = _ := by ring

#print axioms tangent_operator_bound
run_cmd do
  for a in ← Lean.collectAxioms ``tangent_operator_bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.GenericTangentOperator
