import QatlibOpenQuestions.OpenQuestions.MUB6.FourierAnchorOrigin
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierAnchorOriginData
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierAtlasRadius
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6FourierAtlasRegression

open Qatlib.MUB.FourierAnchorOrigin
open QatlibOpenQuestions.MUB6.FourierAtlasRadius

theorem actual_origin : augmentedResiduals fourier = 0 :=
  fourier_residual_vector

theorem selected_at_origin (X : NormalVector →ₗ[ℝ] PhaseMatrix)
    (Y : (Fin 31 → ℝ) →ₗ[ℝ] NormalVector) (τ : ℝ) (hτ : 0 ≤ τ)
    (selected : NormalVector) (inside : normalNorm selected ≤ τ)
    (solution : Y (augmentedResiduals (centreLift X selected)) = 0)
    (unique : ∃! z, normalNorm z ≤ τ ∧ Y (augmentedResiduals (centreLift X z)) = 0) :
    selected = 0 ∧ centreLift X selected = fourier :=
  unique_wholeball_origin X Y τ hτ selected inside solution unique

theorem actual_edge_accepts_the_rational_certificate
    (magnitude : Phase → ℝ) (project : Phase → Phase) (predicate : Phase → Prop)
    (certificate : ∀ Q, magnitude (project (Q - checkerPhase)) ≤ 7 / 40 → predicate Q)
    (δ : Phase) (fixed : project δ = δ) (small : magnitude δ ≤ radius) :
    predicate (edgePhase + δ) :=
  at_edge magnitude project predicate certificate δ fixed small

open Lean in
run_cmd do
  for decl in [``actual_origin, ``selected_at_origin, ``actual_edge_accepts_the_rational_certificate,
      ``Qatlib.MUB.FourierAnchorOrigin.Data.both_seven_dimensional_boxes_contain_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end MUB6FourierAtlasRegression
