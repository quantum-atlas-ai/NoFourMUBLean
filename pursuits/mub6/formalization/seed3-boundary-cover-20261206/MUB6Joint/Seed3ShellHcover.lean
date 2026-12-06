import MUB6Joint.Seed3CapHcover
import MUB6Joint.Seed3BallShell
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.Seed3CapHcover
open NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas
open MUB6Joint.Seed3BallShell (P U t lamF ball)

/-- The hcover field of the actual Seed 3 shell uses its original published cap index. -/
theorem shell_hcover
    (method : Mixed.LocalMethod P U (SourceData.Seed3.radius : ℝ) (SourceData.Seed3.budget : ℝ) t lamF)
    (w : Fin 4 → ℝ) (hw : wnorm w = (ball method).r) :
    ∃ j : Fin 32, w ∈ {x | (publishedCaps j).Hits (ball method).r x} :=
  published_hcover w hw

#print axioms shell_hcover
run_cmd do
  for ax in ← Lean.collectAxioms ``shell_hcover do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.Seed3CapHcover
