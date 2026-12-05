import MUB6Joint.PilotBox.CapGramInput
import QatlibOpenQuestions.OpenQuestions.MUB6.Group00CornerBounds.Seed2346.Part05
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2346.Tables
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 30000

namespace MUB6Joint.PilotBox.BoundaryGram.Seed2346
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346

namespace Cap021

/-- The published cap in the original array. -/
def cap : Cap := caps 21

private theorem den_pos : 0 < cap.den := by decide +kernel

namespace Target
open QatlibOpenQuestions.OpenQuestions.MUB6.Group00CornerBounds.Seed2346.Cap021.Target

private theorem normal_eq :
    normal = ![(cap.a : ℚ), (cap.b : ℚ), (cap.c : ℚ), (cap.d : ℚ), -(cap.num : ℚ) / cap.den] := by
  funext j
  fin_cases j <;> decide +kernel

/-- A point in the original boundary cap satisfies the checked target norm
whenever its true normalized output meets the published predictor budget. -/
theorem norm_lt_one {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ}
    (sphere : ∑ i, (w i)^2 = r^2) (hit : cap.Hits r w)
    (actual : Fin 4 → ℝ)
    (residual : let z : Fin 5 → ℝ := Fin.snoc (fun i : Fin 4 => w i / r) 1
      ∑ j, (actual j - ∑ i, (predictor j i : ℝ) * z i)^2 < (budget : ℝ)^2) :
    ∑ j, (actual j)^2 < 1 :=
  CapGramInput.inside cap normal normal_eq predictor budget (by decide +kernel) perturbed_inside
    hr den_pos sphere hit actual residual

#print axioms norm_lt_one
run_cmd do
  for ax in ← Lean.collectAxioms ``norm_lt_one do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end Target

end Cap021

namespace Cap022

/-- The published cap in the original array. -/
def cap : Cap := caps 22

private theorem den_pos : 0 < cap.den := by decide +kernel

namespace Target
open QatlibOpenQuestions.OpenQuestions.MUB6.Group00CornerBounds.Seed2346.Cap022.Target

private theorem normal_eq :
    normal = ![(cap.a : ℚ), (cap.b : ℚ), (cap.c : ℚ), (cap.d : ℚ), -(cap.num : ℚ) / cap.den] := by
  funext j
  fin_cases j <;> decide +kernel

/-- A point in the original boundary cap satisfies the checked target norm
whenever its true normalized output meets the published predictor budget. -/
theorem norm_lt_one {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ}
    (sphere : ∑ i, (w i)^2 = r^2) (hit : cap.Hits r w)
    (actual : Fin 4 → ℝ)
    (residual : let z : Fin 5 → ℝ := Fin.snoc (fun i : Fin 4 => w i / r) 1
      ∑ j, (actual j - ∑ i, (predictor j i : ℝ) * z i)^2 < (budget : ℝ)^2) :
    ∑ j, (actual j)^2 < 1 :=
  CapGramInput.inside cap normal normal_eq predictor budget (by decide +kernel) perturbed_inside
    hr den_pos sphere hit actual residual

#print axioms norm_lt_one
run_cmd do
  for ax in ← Lean.collectAxioms ``norm_lt_one do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end Target

end Cap022

namespace Cap023

/-- The published cap in the original array. -/
def cap : Cap := caps 23

private theorem den_pos : 0 < cap.den := by decide +kernel

namespace Target
open QatlibOpenQuestions.OpenQuestions.MUB6.Group00CornerBounds.Seed2346.Cap023.Target

private theorem normal_eq :
    normal = ![(cap.a : ℚ), (cap.b : ℚ), (cap.c : ℚ), (cap.d : ℚ), -(cap.num : ℚ) / cap.den] := by
  funext j
  fin_cases j <;> decide +kernel

/-- A point in the original boundary cap satisfies the checked target norm
whenever its true normalized output meets the published predictor budget. -/
theorem norm_lt_one {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ}
    (sphere : ∑ i, (w i)^2 = r^2) (hit : cap.Hits r w)
    (actual : Fin 4 → ℝ)
    (residual : let z : Fin 5 → ℝ := Fin.snoc (fun i : Fin 4 => w i / r) 1
      ∑ j, (actual j - ∑ i, (predictor j i : ℝ) * z i)^2 < (budget : ℝ)^2) :
    ∑ j, (actual j)^2 < 1 :=
  CapGramInput.inside cap normal normal_eq predictor budget (by decide +kernel) perturbed_inside
    hr den_pos sphere hit actual residual

#print axioms norm_lt_one
run_cmd do
  for ax in ← Lean.collectAxioms ``norm_lt_one do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end Target

end Cap023

namespace Cap024

/-- The published cap in the original array. -/
def cap : Cap := caps 24

private theorem den_pos : 0 < cap.den := by decide +kernel

namespace Target
open QatlibOpenQuestions.OpenQuestions.MUB6.Group00CornerBounds.Seed2346.Cap024.Target

private theorem normal_eq :
    normal = ![(cap.a : ℚ), (cap.b : ℚ), (cap.c : ℚ), (cap.d : ℚ), -(cap.num : ℚ) / cap.den] := by
  funext j
  fin_cases j <;> decide +kernel

/-- A point in the original boundary cap satisfies the checked target norm
whenever its true normalized output meets the published predictor budget. -/
theorem norm_lt_one {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ}
    (sphere : ∑ i, (w i)^2 = r^2) (hit : cap.Hits r w)
    (actual : Fin 4 → ℝ)
    (residual : let z : Fin 5 → ℝ := Fin.snoc (fun i : Fin 4 => w i / r) 1
      ∑ j, (actual j - ∑ i, (predictor j i : ℝ) * z i)^2 < (budget : ℝ)^2) :
    ∑ j, (actual j)^2 < 1 :=
  CapGramInput.inside cap normal normal_eq predictor budget (by decide +kernel) perturbed_inside
    hr den_pos sphere hit actual residual

#print axioms norm_lt_one
run_cmd do
  for ax in ← Lean.collectAxioms ``norm_lt_one do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end Target

end Cap024

end MUB6Joint.PilotBox.BoundaryGram.Seed2346
