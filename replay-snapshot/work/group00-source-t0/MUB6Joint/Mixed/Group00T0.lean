import QatlibOpenQuestions.OpenQuestions.MUB6.PilotT0Seed2346
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2346.Tables
import QatlibOpenQuestions.OpenQuestions.MUB6.PilotT0Seed2569
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2569.Tables
import QatlibOpenQuestions.OpenQuestions.MUB6.PilotT0Seed2598
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2598.Tables
import QatlibOpenQuestions.OpenQuestions.MUB6.PilotT0Seed2634
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2634.Tables
import MUB6Joint.Mixed.PhysicalAffineCap
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.AffineCaps
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer QatlibOpenQuestions.MUB6.SeedAtlas

/-- All released same-corner transfers at the four pilot seeds, in original seed and cap order. -/
noncomputable def verified : Fin 19 → {p : ChartedEntry × Cap // p.1.Valid ∧ NamesCap p.1 p.2} :=
  ![⟨(Shard2346to2347.row2346cap11, Polar.Generated.Seed2346.caps 11), Shard2346to2347.row2346cap11_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2569to2570.row2569cap0, Polar.Generated.Seed2569.caps 0), Shard2569to2570.row2569cap0_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2569to2570.row2569cap1, Polar.Generated.Seed2569.caps 1), Shard2569to2570.row2569cap1_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2569to2570.row2569cap3, Polar.Generated.Seed2569.caps 3), Shard2569to2570.row2569cap3_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2598to2599.row2598cap0, Polar.Generated.Seed2598.caps 0), Shard2598to2599.row2598cap0_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2598to2599.row2598cap4, Polar.Generated.Seed2598.caps 4), Shard2598to2599.row2598cap4_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2598to2599.row2598cap6, Polar.Generated.Seed2598.caps 6), Shard2598to2599.row2598cap6_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2598to2599.row2598cap7, Polar.Generated.Seed2598.caps 7), Shard2598to2599.row2598cap7_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2598to2599.row2598cap8, Polar.Generated.Seed2598.caps 8), Shard2598to2599.row2598cap8_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2634to2635.row2634cap0, Polar.Generated.Seed2634.caps 0), Shard2634to2635.row2634cap0_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2634to2635.row2634cap1, Polar.Generated.Seed2634.caps 1), Shard2634to2635.row2634cap1_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2634to2635.row2634cap2, Polar.Generated.Seed2634.caps 2), Shard2634to2635.row2634cap2_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2634to2635.row2634cap3, Polar.Generated.Seed2634.caps 3), Shard2634to2635.row2634cap3_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2634to2635.row2634cap4, Polar.Generated.Seed2634.caps 4), Shard2634to2635.row2634cap4_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2634to2635.row2634cap5, Polar.Generated.Seed2634.caps 5), Shard2634to2635.row2634cap5_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2634to2635.row2634cap6, Polar.Generated.Seed2634.caps 6), Shard2634to2635.row2634cap6_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2634to2635.row2634cap7, Polar.Generated.Seed2634.caps 7), Shard2634to2635.row2634cap7_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2634to2635.row2634cap8, Polar.Generated.Seed2634.caps 8), Shard2634to2635.row2634cap8_valid, by unfold NamesCap; decide +kernel⟩,
    ⟨(Shard2634to2635.row2634cap38, Polar.Generated.Seed2634.caps 38), Shard2634to2635.row2634cap38_valid, by unfold NamesCap; decide +kernel⟩]

/-- Every physical hit of the nineteen checked pilot caps satisfies the strict interior and exact winding equations. -/
theorem interiors (i : Fin 19) {w : Fin 4 → ℝ}
    (sphere : Real.sqrt (∑ j, w j ^ 2) = ((verified i).val.1.sourceChart.radius : ℝ))
    (hit : (verified i).val.2.Hits ((verified i).val.1.sourceChart.radius : ℝ) w) :
    ∃ u : Fin 4 → ℝ, Real.sqrt (∑ j, u j ^ 2) < ((verified i).val.1.targetChart.radius : ℝ) ∧
      ∀ j, ((verified i).val.1.targetChart.center j : ℝ) + (∑ k, ((verified i).val.1.targetChart.frame j k : ℝ) * u k) =
        ((verified i).val.1.sourceChart.center j : ℝ) + (∑ k, ((verified i).val.1.sourceChart.frame j k : ℝ) * w k) +
          2 * Real.pi * ((verified i).val.1.winding j : ℝ) :=
  physical_interior (verified i).property.1 (verified i).property.2 sphere hit

#print axioms interiors
run_cmd do
  for ax in ← Lean.collectAxioms ``interiors do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.AffineCaps
