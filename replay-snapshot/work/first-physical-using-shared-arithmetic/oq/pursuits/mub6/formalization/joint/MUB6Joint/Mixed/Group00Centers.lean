import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2346
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2569
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2598
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2634
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
#print axioms QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record2346.horizontal_oriented_root
#print axioms QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record2346.vertical_oriented_root
#print axioms QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record2569.horizontal_oriented_root
#print axioms QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record2569.vertical_oriented_root
#print axioms QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record2598.horizontal_oriented_root
#print axioms QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record2598.vertical_oriented_root
#print axioms QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record2634.horizontal_oriented_root
#print axioms QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record2634.vertical_oriented_root
run_cmd do
  for decl in #[``QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record2346.horizontal_oriented_root, ``QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record2346.vertical_oriented_root, ``QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record2569.horizontal_oriented_root, ``QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record2569.vertical_oriented_root, ``QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record2598.horizontal_oriented_root, ``QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record2598.vertical_oriented_root, ``QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record2634.horizontal_oriented_root, ``QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record2634.vertical_oriented_root] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
