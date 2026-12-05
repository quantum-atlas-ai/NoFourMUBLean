import MUB6Joint.FirstTerminal
import MUB6Joint.Seed0Levels
import QatlibOpenQuestions.OpenQuestions.MUB6.StageCTerminalDigits
import Lean.Util.CollectAxioms

/-! The first-seed hleaf field reduced to the remaining genuinely undecided leaves. -/

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.FirstLeafCases
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.StageC
open QatlibOpenQuestions.MUB6 StageCAdaptiveGrid
open QatlibOpenQuestions.MUB6.SeedAtlas Seed0CyclicLevels StageCCyclicColumn StageCTerminal.Seed0_0_741
open Seed0Support (label)

def level : Address → Level
  | .coarse _ => .coarse | .second _ => .second | .third _ => .third | .last _ => .terminal

def digits : (q : Address) → Cell (level q).size
  | .coarse b => b | .second b => b | .third b => b | .last b => b

private theorem midpoint (q : Address) (i : Fin 6) :
    (((level q).ticks (digits q) i : ℤ) : ℝ)/576 = q.phase i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · cases q <;> simp [level,digits,Level.ticks,Address.phase,center]
  · rw [tick_mid]
    cases q <;> rfl

private theorem half_width (q : Address) : ((level q).half : ℝ) = q.radius := by
  cases q <;> norm_num [level,Level.half,Level.size,Address.radius,StageCGrid.half]

/-- A physical integer column certificate for this box at its own resolution. -/
def Flag (q : Address) : Prop := ∃ i : I6, (level q).band.miss
  (code (fun j => (level q).ticks (digits q) j - snap (FirstRoundedCenter.stored j (finSumFinEquiv i)))) = true

/-- Membership in the exact final-bin catalogue, expressed on the grid address. -/
def Listed : Address → Prop
  | .last b => StageCTerminal.address b ∈ owners.flatMap (fun p => p.1.bins)
  | _ => False

/-- Continuous physical exclusion on one selected leaf with the actual rounded Stage C input. -/
def Rejects (q : Address) : Prop := ∀ δ : RMat6,
  Admissible FirstBall.directions FirstRecordFrame.gridH FirstRecordFrame.gridN
    FirstRecordFrame.gridCol FirstRecordFrame.gridF δ →
    LeafRej FirstBall.gridCenter δ (fun j => q.phase (finSumFinEquiv j)) q.radius

private theorem reject_flag {q : Address} (h : Flag q) : Rejects q := by
  obtain ⟨i,hi⟩ := h
  intro δ adm
  simpa only [midpoint,half_width] using Seed0Levels.reject (level q) (digits q) i hi δ adm

private theorem terminal_phase (b : Cell 96) (i : Fin 6) :
    StageCTerminal.phase (StageCTerminal.address b) i = (Address.last b).phase i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [StageCTerminal.phase, StageCTerminal.digit, Address.phase, center]
  · simp only [StageCTerminal.phase, StageCTerminal.digit_address, Address.phase, center,
      Fin.cases_succ, StageCGrid.mid]
    push_cast
    ring

/-- Full source hleaf disjunction; further rejection proofs are needed only on bins
that have no integer column flag and no verified terminal-label assignment. -/
theorem field (q : Address) (remaining : ¬Flag q → ¬Listed q → Rejects q) :
    Rejects q ∨ ∃ i : Fin 741, ∀ x : I6 → ℝ, ∑ j, x j = 0 →
      ∑ j, (x j)^2 ≤ 29/6*q.radius^2 → InLabel
        (fun j => StageCTerminal.phase (label i).center (finSumFinEquiv j)) (label i).radius
        (fun j => e (q.phase (finSumFinEquiv j) + x j)) := by
  by_cases f : Flag q
  · exact Or.inl (reject_flag f)
  by_cases keep : Listed q
  · right
    cases q with
    | coarse b => exact False.elim keep
    | second b => exact False.elim keep
    | third b => exact False.elim keep
    | last b =>
      obtain ⟨i,_,h⟩ := FirstTerminal.covered (StageCTerminal.address b) keep
      refine ⟨i, ?_⟩
      simpa only [terminal_phase, Address.radius, StageCGrid.half, Nat.cast_ofNat,
        show (2:ℝ)*96 = 192 by norm_num] using h
  · exact Or.inl (remaining f keep)

#print axioms field
run_cmd do
  for ax in ← Lean.collectAxioms ``field do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.FirstLeafCases
