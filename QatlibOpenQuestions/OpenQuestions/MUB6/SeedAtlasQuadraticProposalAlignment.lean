module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstHessianPhase
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasQuadraticResidualData
import Mathlib.Algebra.BigOperators.Field
import Lean.Util.CollectAxioms

/-!
# Common source coefficients for the physical quadratic correction and its residual packet
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.QuadraticProposal
open NormalBasis (Cell frame frame_int xnum xscale normalCombination normalColumn)
open HessianTensorTransport (order coefficients)
open SourceChartCoordinates (quadraticColumn)

set_option maxRecDepth 100000 in
theorem same_numerators (k : Fin 21) (j : Fin 16) : zNum k j = FirstHessian.numerator k j := rfl

theorem source_idx (j : Fin 16) : order (leftParam j,rightParam j) = j := by
  have all : ∀ j : Fin 16, order (leftParam j,rightParam j) = j := by decide +kernel
  exact all j

/-- Each normalized source integer in the residual is exactly the corresponding entry
of the 36-dimensional quadratic coefficient whose operator norm was checked. -/
theorem coefficient_at (p : Cell) (j : Fin 16) :
    quadraticColumn (coefficients FirstHessian.proposal) (leftParam j) (rightParam j) p.1 p.2 =
      (hNum p.1 p.2 j : ℝ)/(FirstTangent.uDen:ℝ) := by
  have src := binds_hessian p j
  simp only [hessianCheck,decide_eq_true_eq] at src
  have hnum : (hNum p.1 p.2 j:ℝ) = ∑ k, (xnum p k:ℝ)*(zNum k j:ℝ) := by exact_mod_cast src
  have d : (FirstTangent.uDen:ℝ) = (xscale:ℝ)*(FirstHessian.scale:ℝ) := by
    exact_mod_cast (show FirstTangent.uDen=xscale*FirstHessian.scale from original_denominator)
  rw [hnum,Finset.sum_div]
  simp only [quadraticColumn,normalCombination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    coefficients,source_idx]
  apply Finset.sum_congr rfl
  intro k _
  change FirstHessian.proposal k j * frame p k = _
  rw [frame_int,FirstHessian.proposal,← same_numerators k j,d,div_mul_div_comm]
  rw [mul_comm (zNum k j:ℝ) (xnum p k:ℝ),mul_comm (FirstHessian.scale:ℝ) (xscale:ℝ)]

#print axioms coefficient_at
run_cmd do
  for n in [``same_numerators,``source_idx,``coefficient_at] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.QuadraticProposal
