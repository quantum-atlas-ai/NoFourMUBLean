import MUB6Joint.PilotBox.Cap2346Subdiv.TargetReadout
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group08
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open GramContinuation (Phase)
open CornerOutputMatrix (action real_matrix)
open Cap2346Output (backData backScale)

/-- The published target frame for seed 2711 in its original coordinates. -/
def frame2711 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![![(-7762673908283391/73786976294838206464), (-7911283110318059/36028797018963968), (-2493425609649295/4503599627370496), (-8947438753711329/9007199254740992)], ![(2226035982919819/2305843009213693952), (1894968876917555/4503599627370496), (-337641043392039/2251799813685248), (-3084029218277043/4503599627370496)], ![(7453071609601873/288230376151711744), (-4655022851988493/72057594037927936), (4738901082274461/9007199254740992), (-2788353747962119/4503599627370496)], ![(-7543833549220591/288230376151711744), (-1708540748838529/36028797018963968), (4652115445959751/9007199254740992), (-5701156758373263/9007199254740992)]]

private theorem back_rat :
    (Matrix.of fun i j => (backData i j : ℚ) / backScale) =
      Group08.seed2711.radius • frame2711 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem back_real :
    targetBack = (Group08.seed2711.radius : ℝ) • (Rat.castHom ℝ).mapMatrix frame2711 := by
  ext i j
  have r := congrFun (congrFun back_rat i) j
  change (backData i j : ℚ) / (backScale : ℚ) =
    Group08.seed2711.radius * frame2711 i j at r
  change (backData i j : ℝ) / (backScale : ℝ) =
    (Group08.seed2711.radius : ℝ) * (frame2711 i j : ℝ)
  exact_mod_cast r

private theorem rad_pos : (0 : ℝ) < Group08.seed2711.radius := by
  exact_mod_cast (show (0 : ℚ) < Group08.seed2711.radius by decide +kernel)

/-- Undo only the original radius normalization to obtain a target parameter. -/
noncomputable def parameter2711 (P : Phase) : EuclideanSpace ℝ (Fin 4) :=
  (Group08.seed2711.radius : ℝ) • (targetRead P + targetOffset Real.pi)

/-- The normalized unit-ball certificate yields strict interior at the actual target radius. -/
theorem parameter_inside (P : Phase)
    (inside : ∑ i, ((targetRead P + targetOffset Real.pi) i)^2 < 1) :
    ‖parameter2711 P‖ < (Group08.seed2711.radius : ℝ) := by
  have hn : ‖targetRead P + targetOffset Real.pi‖ < 1 := by
    apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    simpa only [EuclideanSpace.real_norm_sq_eq, one_pow] using inside
  rw [parameter2711, norm_smul, Real.norm_eq_abs, abs_of_pos rad_pos]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hn rad_pos

/-- The actual target coordinates recover the source corner plus the exact winding. -/
theorem parameter_readout (P : Phase) (i : Fin 4) :
    (targetCenter i : ℝ) +
      (action ((Rat.castHom ℝ).mapMatrix frame2711) (parameter2711 P)) i =
    cornerRead P i + 2*Real.pi*(capWinding i : ℝ) := by
  have h := target_readout P Real.pi i
  rw [back_real] at h
  have act :
      action ((Rat.castHom ℝ).mapMatrix frame2711) (parameter2711 P) =
        action ((Group08.seed2711.radius : ℝ) • (Rat.castHom ℝ).mapMatrix frame2711)
          (targetRead P + targetOffset Real.pi) := by
    change WithLp.toLp 2 (((Rat.castHom ℝ).mapMatrix frame2711) *ᵥ
      ((Group08.seed2711.radius : ℝ) • WithLp.ofLp (targetRead P + targetOffset Real.pi))) =
      WithLp.toLp 2 (((Group08.seed2711.radius : ℝ) • (Rat.castHom ℝ).mapMatrix frame2711) *ᵥ
        WithLp.ofLp (targetRead P + targetOffset Real.pi))
    rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
  rw [act]
  exact h

#print axioms parameter_inside
#print axioms parameter_readout
run_cmd do
  for thm in [``parameter_inside, ``parameter_readout] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346Subdiv
