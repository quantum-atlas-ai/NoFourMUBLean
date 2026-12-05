"""Use the same released radius and error budget with the prospective verified phase and tangent bounds."""
from continue_proofs_dec03 import build,t

project=t/"oq-mub6-70cd56c9"
source=project/"QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSeedOneEnclosure.lean"
source.write_text("""module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedOneScalars
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceEnclosure
import Lean.Util.CollectAxioms

/-!
# The original radius and phase error budget for the second seed
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed1
open PublishedProjection (RowConvention)

/-- Reserve explicit center and tangent allowances in the original seed's error budget. -/
def calibrated : Bounds := { source with gapP := 1/2^18, gapU := 1/1024 }

/-- The adjusted center and tangent allowances fit the strict error inequality at the original radius. -/
theorem passes : calibrated.passes = true := by decide +kernel

/-- The scalar correction uses exactly the displayed published radius and phase error budget. -/
theorem original_radius_budget : calibrated.r = source.r ∧ calibrated.budget = source.budget :=
  ⟨rfl,rfl⟩

/-- Apply the real formalized whole-ball continuation to the supplied physical data
at the same published radius and normal budget. -/
theorem enclosure (conv : RowConvention) : SourceEnclosure.BoundedEnclosure calibrated conv := by
  apply SourceEnclosure.enclosure_of_frame_le calibrated passes
  exact (Rat.cast_le (K := ℝ)).mpr (by decide +kernel)

#print axioms enclosure
run_cmd do
  for name in #[``passes, ``original_radius_budget, ``enclosure] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed1
""")
build("seed1-use-adjusted-center-and-frame-allowances-at-original-radius",project,
      ["QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedOneEnclosure"],4)
