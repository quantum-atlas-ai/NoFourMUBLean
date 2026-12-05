"""Generate exact rational LDL proof data for the cap-specific Gram readout."""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

run = Path(__file__).resolve().parent
sys.path.insert(0,str(run.parent/'mub6-fourier-sc175-20261204/pursuits/mub6/experiments'))
from atlas_affine_transfers import ldl, matmul
from export_fourier_seed_enclosures import rational, vector

config = json.loads((run/'group00-cap001-2346-exact-output-matrices.json').read_bytes())
A = [[Q(x,config['gram_den']) for x in row] for row in config['gram']]
G = matmul(A,list(map(list,zip(*A))))
tri, diag = ldl([[Q(677)**2*(i==j)-G[i][j] for j in range(4)] for i in range(4)])
L = zip(*tri)
mat = '!['+',\n    '.join(vector(map(rational,row)) for row in L)+']'
d = vector(map(rational,diag))
code=f'''import MUB6Joint.PilotBox.TransposeGramBound
import MUB6Joint.PilotBox.Cap2346Output
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346GramFactor
open Matrix CornerOutputMatrix TransposeGramBound
open Cap2346Output (gramData gram_output phaseScale)
open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis (xscale)
open TangentArithmetic (inverseScale)

/-- Exact factor of the complement of the weighted Gram operator. -/
def lower : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of {mat}

/-- Strictly positive pivots of the complement of the weighted Gram operator. -/
def pivots : Fin 4 → ℚ := {d}

private def ratio : Matrix (Fin 4) (Fin 30) ℚ :=
  Matrix.of fun i j => (gramData i j : ℚ) / (phaseScale * xscale * inverseScale : ℤ)

private theorem gram_exact :
    (677 : ℚ)^2 • (1 : Matrix (Fin 4) (Fin 4) ℚ) - ratio * ratioᵀ =
      lower * diagonal pivots * lowerᵀ := by
  ext i j
  revert i j
  decide +kernel

/-- The actual Cap001 target Gram operator has squared norm at most 677 squared. -/
theorem norm_le (z : EuclideanSpace ℝ (Fin 30)) :
    ‖action gram_output z‖ ≤ 677 * ‖z‖ := by
  let L : Matrix (Fin 4) (Fin 4) ℝ := lower.map (Rat.cast : ℚ → ℝ)
  let d : Fin 4 → ℝ := fun i => (pivots i : ℝ)
  refine factor gram_output L d 677 (by norm_num) ?_ ?_ z
  · intro i
    exact_mod_cast (show 0 ≤ pivots i by revert i; decide +kernel)
  · ext i j
    have entry := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => (M i j : ℝ)) gram_exact
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.map_apply,
      ratio, gram_output, real_matrix, Matrix.of_apply, L, d,
      Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_div,
      Rat.cast_ite, Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using entry

#print axioms norm_le
run_cmd do
  for ax in ← Lean.collectAxioms ``norm_le do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

end MUB6Joint.PilotBox.Cap2346GramFactor
'''
(run/'group00-geometry-qa/MUB6Joint/PilotBox/Cap2346GramFactor.lean').write_text(code)
