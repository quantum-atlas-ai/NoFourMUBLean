module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedZeroEnvelope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

open Metric Filter
open scoped Topology ContDiff
open QatlibOpenQuestions.MUB6.SeedZeroEnvelope

set_option autoImplicit false
set_option warningAsError true

private abbrev Param := EuclideanSpace ℝ (Fin 4)
private abbrev Normal := EuclideanSpace ℝ (Fin 21)
private abbrev Gram := EuclideanSpace ℝ (Fin 30)
private abbrev Phase := EuclideanSpace ℝ (Fin 36)

example (G : Param × Normal → Normal) (J : Param → Normal → Normal →L[ℝ] Normal)
    (F : Param × Normal → Gram) (hG : ContDiff ℝ ω G) (hF : ContDiff ℝ ω F)
    (hd : ∀ w ∈ closedBall 0 (sourceRadius : ℝ), ∀ z ∈ closedBall 0 (23 / 10000 : ℝ),
      HasFDerivAt (fun y => G (w, y)) (J w z) z)
    (hq : ∀ w ∈ closedBall 0 (sourceRadius : ℝ), ∀ z ∈ closedBall 0 (23 / 10000 : ℝ),
      ‖ContinuousLinearMap.id ℝ Normal - J w z‖ ≤ (rate : ℝ))
    (hb : ∀ w ∈ closedBall 0 (sourceRadius : ℝ), ‖G (w, 0)‖ ≤ (residual : ℝ))
    (germ : Param → Normal) (hg : ∀ᶠ w in 𝓝 (0 : Param),
      germ w ∈ closedBall 0 (23 / 10000 : ℝ) ∧ G (w, germ w) = 0 ∧ F (w, germ w) = 0) :
    ∃ z : Param → Normal, ∀ w ∈ closedBall 0 (sourceRadius : ℝ),
      z w ∈ ball 0 (23 / 10000 : ℝ) ∧ F (w, z w) = 0 := by
  have hτ : (correctionRadius : ℝ) = 23 / 10000 := by norm_num [correctionRadius]
  simpa only [hτ] using corrected_full_residual G J F hG hF
    (by simpa only [hτ] using hd) (by simpa only [hτ] using hq) hb germ
    (by simpa only [hτ] using hg)

example (Q P₀ P U₀ U : Phase)
    (hd : ‖Q - P₀ - U₀‖ ≤ (direct : ℝ))
    (hp : ‖P₀ - P‖ ≤ 1 / 30000)
    (hu : ‖U₀ - U‖ ≤ (radiusUpper : ℝ) / 2^28) :
    ‖Q - P - U‖ < (5560695046782241 / 576460752303423488 : ℝ) := by
  simpa only [sourceBudget, Rat.cast_div, Rat.cast_ofNat] using stored_envelope Q P₀ P U₀ U hd hp hu

run_cmd
  for decl in [``scalar_checks, ``analytic_correction, ``extend_center_identity,
      ``corrected_full_residual, ``stored_envelope] do
    for ax in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}."
