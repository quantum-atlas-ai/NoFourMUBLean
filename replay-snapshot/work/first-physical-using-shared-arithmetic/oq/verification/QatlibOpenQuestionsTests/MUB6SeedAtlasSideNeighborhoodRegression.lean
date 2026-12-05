module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterEllipsoid
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas.Neighborhood
open QatlibOpenQuestions.MUB6.SeedAtlas.Neighborhood.Seed0

example : 0 < smallRadius ∧ smallRadius < (originalRadius:ℝ) := radius_subdomain

run_cmd
  for n in #[``equations_seed_delta, ``roots_for_nearby_seeds, ``nearby_oriented_roots,
      ``frame_row_bound, ``physicalSeed_mem, ``ellipsoid_oriented_roots] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in the actual four-parameter side neighbourhood {n}"

#print axioms ellipsoid_oriented_roots
