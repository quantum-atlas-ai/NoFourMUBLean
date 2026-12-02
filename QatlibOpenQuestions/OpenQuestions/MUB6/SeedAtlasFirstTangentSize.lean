module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstTangent
public import QatlibOpenQuestions.OpenQuestions.MUB6.TangentGramBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Operator and Frobenius bounds for the same seed-zero tangent proposal used by the Hessian
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent
open NormalBasis (Cell)
open QatlibOpenQuestions.MUB6.TangentGram (pivotCheck gap energy_le)

def spectralNum (p : Cell) (j : Param) : ℤ := 10^6*uRaw p.1 p.2 j
def spectralBound : ℤ := 1000001*uDen

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem source_spectral_pivots : pivotCheck 4 (gap spectralNum spectralBound) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem source_tangent_mass : (∑ j, ∑ p : Cell, (uRaw p.1 p.2 j)^2) ≤ (2*uDen)^2 := by decide +kernel

private theorem proposal_entry (p : Cell) (j : Param) :
    proposalFrame p j = (uRaw p.1 p.2 j:ℝ)/(uDen:ℝ) := by
  simp only [proposalFrame,u0,Rat.cast_div,Rat.cast_intCast]

theorem proposal_frobenius : magnitude proposalFrame ≤ 2 := by
  have d : 0 < (uDen:ℝ) := by norm_num [uDen]
  have raw : (∑ j, ∑ p : Cell, (uRaw p.1 p.2 j:ℝ)^2) ≤ (2*(uDen:ℝ))^2 := by exact_mod_cast source_tangent_mass
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  simp only [proposal_entry,div_pow,← Finset.sum_div]
  apply (div_le_iff₀ (sq_pos_of_pos d)).mpr
  simpa only [mul_pow] using raw

/-- Uniform on all four real inputs, with no direction sampling. -/
theorem proposal_operator (x : Param → ℝ) :
    Real.sqrt (∑ p : Cell, ((proposalFrame *ᵥ x) p)^2) ≤ (1000001/10^6:ℝ)*Real.sqrt (∑ j, (x j)^2) := by
  let c : ℝ := 10^6*(uDen:ℝ)
  have d : 0 < (uDen:ℝ) := by norm_num [uDen]
  have pos : 0 < c^2 := sq_pos_of_pos (mul_pos (by norm_num) d)
  have row (p : Cell) : (∑ j, (spectralNum p j:ℝ)*x j) = c*(proposalFrame*ᵥx) p := by
    change _ = c*(∑ j, proposalFrame p j*x j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [proposal_entry,spectralNum]
    push_cast
    dsimp only [c]
    field_simp [d.ne']
    ring
  have b : (spectralBound:ℝ) = c*(1000001/10^6:ℝ) := by
    simp only [spectralBound,c,Int.cast_mul,Int.cast_ofNat]
    ring
  have est := energy_le spectralNum spectralBound source_spectral_pivots x
  simp only [row,b,mul_pow,← Finset.mul_sum,mul_assoc] at est
  have e := (mul_le_mul_iff_right₀ pos).mp est
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact e

#print axioms proposal_operator
run_cmd do
  for n in [``source_spectral_pivots,``source_tangent_mass,``proposal_operator,``proposal_frobenius] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent
