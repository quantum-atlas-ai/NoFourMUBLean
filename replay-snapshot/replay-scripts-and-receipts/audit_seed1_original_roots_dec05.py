from continue_proofs_dec03 import t,build
p=t/"oq-mub6-70cd56c9"
path=p/"QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSeedOneRootAudit.lean"
path.write_text("""import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record0001
import Lean.Util.CollectAxioms

open QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record0001

#print axioms horizontal_oriented_root
#print axioms vertical_oriented_root
run_cmd do
  for decl in [``horizontal_oriented_root, ``vertical_oriented_root] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
""")
build("seed1-audit-two-original-center-side-roots",p,
      ["QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedOneRootAudit"],2)
