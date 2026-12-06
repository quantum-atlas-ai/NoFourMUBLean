module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoRawCubicData
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed2.CubicData
def row00 (i : Fin 5) : Fin 30 := ⟨0+i.val,by omega⟩
theorem round00 : ∀ (i : Fin 5) (j : Fin 64), roundCheck (row00 i) j=true := by decide +kernel
theorem gram00 : ∀ (i : Fin 5) (j : Fin 30), gramCheck (row00 i) j=true := by decide +kernel
#print axioms round00
#print axioms gram00
run_cmd do
  for n in [``round00,``gram00] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed2.CubicData
