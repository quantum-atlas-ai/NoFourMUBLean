module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoRawCubicData
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed2.CubicData
def row20 (i : Fin 5) : Fin 30 := ⟨20+i.val,by omega⟩
theorem round20 : ∀ (i : Fin 5) (j : Fin 64), roundCheck (row20 i) j=true := by decide +kernel
theorem gram20 : ∀ (i : Fin 5) (j : Fin 30), gramCheck (row20 i) j=true := by decide +kernel
#print axioms round20
#print axioms gram20
run_cmd do
  for n in [``round20,``gram20] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed2.CubicData
