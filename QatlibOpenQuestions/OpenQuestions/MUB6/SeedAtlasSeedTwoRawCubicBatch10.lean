module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoRawCubicData
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed2.CubicData
def row10 (i : Fin 5) : Fin 30 := ⟨10+i.val,by omega⟩
theorem round10 : ∀ (i : Fin 5) (j : Fin 64), roundCheck (row10 i) j=true := by decide +kernel
theorem gram10 : ∀ (i : Fin 5) (j : Fin 30), gramCheck (row10 i) j=true := by decide +kernel
#print axioms round10
#print axioms gram10
run_cmd do
  for n in [``round10,``gram10] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed2.CubicData
