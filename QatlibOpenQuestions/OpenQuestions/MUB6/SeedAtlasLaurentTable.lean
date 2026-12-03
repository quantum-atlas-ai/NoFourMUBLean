module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentStages.Part34
import Lean.Util.CollectAxioms

/-! Coefficients of the original strict discriminant, checked by separate exact convolution identities.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 150000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.SeedAtlas.Laurent.Table

private theorem source_value (χ : Character) : eval χ discriminant = eval χ all := by
  simp only [discriminant,sqNorm,minus_eval,plus_eval,mul_eval,neg_eval,conj_eval,sTwo_eval, sSum_eval, s_eval, vTwo_eval, vSum_eval, v_eval, ac_eval, da_eval, fTwo_eval, bc_eval, eb_eval, fSum_eval, f_eval, sc_eval, x_eval, vc_eval, y_eval, fc_eval, z_eval, qTwo_eval, q_eval, sf_eval, jZero_eval, jc_eval, j_eval, threeQ_eval, gSub_eval, g_eval, etaSub_eval, eta_eval, xy_eval, xz_eval, chiAddA_eval, yz_eval, chiAdd_eval, xyz_eval, chiSubA_eval, qNine_eval, qEighteen_eval, qPair_eval, chiSub_eval, qFifteen_eval, qj_eval, chi_eval, gScale_eval, gSquare_eval, gTerm_eval, chiSquare_eval, all_eval]

private theorem paired : Merge.plus (Merge.plus (constant dc) positive) (Merge.conjugate positive) = all := by decide +kernel

/-- Every radian input evaluates to the constant and the paired real Fourier modes. -/
theorem real_modes (x : Fin 4 → ℝ) :
    Affine.strictR (fun i => Complex.exp ((x i:ℂ)*Complex.I)) = (dc:ℝ) + 2*(eval (radian x) positive).re := by
  have eqn := congrArg Complex.re (expansion x).symm
  rw [source_value,← paired,Merge.plus_eval,Merge.plus_eval,constant_eval,Merge.conjugate_eval] at eqn
  simp at eqn
  linarith

#print axioms real_modes
run_cmd do
  for ax in ← Lean.collectAxioms ``real_modes do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.Laurent.Table
