module

import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasSamples.Record0442
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasSamples.Record2132
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasSamples.Record2479
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasSamples.Record2547
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option autoImplicit false
open QatlibOpenQuestions.MUB6.SeedAtlas.Trig

run_cmd
  for n in #[``Record0442.horizontal_oriented_root, ``Record0442.vertical_oriented_root,
      ``Record2132.horizontal_oriented_root, ``Record2132.vertical_oriented_root,
      ``Record2479.horizontal_oriented_root, ``Record2479.vertical_oriented_root,
      ``Record2547.horizontal_oriented_root, ``Record2547.vertical_oriented_root] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} at actual oriented root {n}"

#print axioms Record0442.horizontal_oriented_root
#print axioms Record2132.vertical_oriented_root
#print axioms Record2479.vertical_oriented_root
#print axioms Record2547.horizontal_oriented_root
