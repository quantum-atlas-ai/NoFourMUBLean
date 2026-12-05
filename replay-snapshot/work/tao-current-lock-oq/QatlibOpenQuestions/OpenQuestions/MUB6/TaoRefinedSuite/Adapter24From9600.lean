module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level24From9600
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 24, indices [9600,9611)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter24From9600

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles24_9600_9611

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell9600, cell9600_ok⟩, ⟨cell9601, cell9601_ok⟩, ⟨cell9602, cell9602_ok⟩, ⟨cell9603, cell9603_ok⟩, ⟨cell9604, cell9604_ok⟩, ⟨cell9605, cell9605_ok⟩, ⟨cell9606, cell9606_ok⟩, ⟨cell9607, cell9607_ok⟩, ⟨cell9608, cell9608_ok⟩, ⟨cell9609, cell9609_ok⟩, ⟨cell9610, cell9610_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-9600
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell9600, cell9600_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 24) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i)

private theorem ok9600 : checkRange 9600 agrees 11 = true := by decide +kernel

private theorem allOk : checkRange 9600 agrees 11 = true :=
  ok9600

theorem supply (j : Nat) (hlo : 9600 ≤ j) (hhi : j < 9611) :
    ∃ c : QuadraticCell, c.level = level24.m ∧ (∀ i, c.digits i = profileDigit level24 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 9600 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 24 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter24From9600
end QatlibOpenQuestions.MUB6.TaoRefined
