import MUB6Joint.PilotGram.Stored2346
import MUB6Joint.PilotGram.Stored2569
import MUB6Joint.PilotGram.Stored2598
import MUB6Joint.PilotGram.Stored2634
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotGram.Group00
open Matrix QatlibOpenQuestions.MUB6.SeedAtlas
open NormalGram StoredJacobian
open QatlibOpenQuestions.MUB6.FourierSeedReuse.Group00 (records)

/-- The frozen derivative has a positive Gram and a canonical left inverse near each of the four original phase matrices. -/
theorem neighborhood (i : Fin 4) (q : Matrix (Fin 6) (Fin 6) ℝ)
    (close : ∀ a b, |q a b-((records.get i).2.val.phases a b:ℝ)| ≤ 1/131072) :
    let A := frozenJac q
    (Aᵀ*A).PosDef ∧ (Aᵀ*A).det ≠ 0 ∧ ((Aᵀ*A)⁻¹*Aᵀ)*A=1 := by
  fin_cases i
  · exact Stored2346.physical_gram q close
  · exact Stored2569.physical_gram q close
  · exact Stored2598.physical_gram q close
  · exact Stored2634.physical_gram q close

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
