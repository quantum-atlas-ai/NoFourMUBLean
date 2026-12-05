from continue_proofs_dec03 import t,w,build
from pathlib import Path
import time
p=t/'group00-geometry-qa';d=t/'pilot-gram-kernel';rel=Path('MUB6Joint/PilotGram/Group00.lean')
numbers=(2346,2569,2598,2634)
source='\n'.join('import MUB6Joint.PilotGram.Stored'+str(i) for i in numbers)+'''
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotGram.Group00
open Matrix QatlibOpenQuestions.MUB6.SeedAtlas
open NormalGram StoredJacobian
open QatlibOpenQuestions.MUB6.FourierSeedReuse (Group00.records)

/-- The frozen derivative has a positive Gram and a canonical left inverse near each of the four original phase matrices. -/
theorem neighborhood (i : Fin 4) (q : Matrix (Fin 6) (Fin 6) ℝ)
    (close : ∀ a b, |q a b-((records.get i).2.val.phases a b:ℝ)| ≤ 1/131072) :
    let A := frozenJac q
    (Aᵀ*A).PosDef ∧ (Aᵀ*A).det ≠ 0 ∧ ((Aᵀ*A)⁻¹*Aᵀ)*A=1 := by
  fin_cases i
'''+''.join(f'  · exact Stored{i}.physical_gram q close\n' for i in numbers)+'''
/-- Gram invertibility at every stored Group00 center, without derivative bounds as hypotheses. -/
theorem centers (i : Fin 4) :
    let A := frozenJac (lift (records.get i).2.val.phases)
    (Aᵀ*A).PosDef ∧ (Aᵀ*A).det ≠ 0 ∧ ((Aᵀ*A)⁻¹*Aᵀ)*A=1 := by
  apply neighborhood i
  intro a b
  have hcast : (lift (records.get i).2.val.phases) a b =
      ((records.get i).2.val.phases a b : ℝ) := rfl
  rw [hcast, sub_self, abs_zero]
  norm_num

#print axioms centers
run_cmd do
  for ax in ← Lean.collectAxioms ``centers do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.PilotGram.Group00
'''
source=source.replace('open QatlibOpenQuestions.MUB6.FourierSeedReuse (Group00.records)','open QatlibOpenQuestions.MUB6.FourierSeedReuse.Group00 (records)')
for root in (p,d):
 f=root/rel
 if f.exists():assert f.read_text()==source
 else:f.write_text(source)
for n in numbers:
 flag=t/f'pilot-actual-frozen-gram-{n}.exit'
 while not flag.is_file():time.sleep(20)
 if flag.read_text().strip()!='0':raise RuntimeError(f'failed original physical derivative input at seed {n}')
build('pilot-actual-gram-whole-resumed',p,['MUB6Joint.PilotGram.Group00'])
