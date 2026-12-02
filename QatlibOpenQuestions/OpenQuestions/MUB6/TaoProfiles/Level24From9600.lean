module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles24_9600_9611

def cell9600 : QuadraticCell :=
  ⟨24, ![9, 9, 9, 13, 13], ![228, 228, 228, 324, 324], 13089970/10^8, 339769949/10^8⟩
theorem cell9600_ok : cell9600.linearCheck = true ∨ cell9600.check = true :=
  Or.inl (by decide +kernel)

def cell9601 : QuadraticCell :=
  ⟨24, ![9, 9, 10, 12, 12], ![228, 228, 252, 300, 300], 13089970/10^8, 374135100/10^8⟩
theorem cell9601_ok : cell9601.linearCheck = true ∨ cell9601.check = true :=
  Or.inl (by decide +kernel)

def cell9602 : QuadraticCell :=
  ⟨24, ![9, 9, 10, 12, 13], ![228, 228, 252, 300, 324], 13089970/10^8, 359422109/10^8⟩
theorem cell9602_ok : cell9602.linearCheck = true ∨ cell9602.check = true :=
  Or.inl (by decide +kernel)

def cell9603 : QuadraticCell :=
  ⟨24, ![9, 9, 10, 13, 13], ![228, 228, 252, 324, 324], 13089970/10^8, 346055485/10^8⟩
theorem cell9603_ok : cell9603.linearCheck = true ∨ cell9603.check = true :=
  Or.inl (by decide +kernel)

def cell9604 : QuadraticCell :=
  ⟨24, ![9, 9, 11, 12, 12], ![228, 228, 276, 300, 300], 13089970/10^8, 372324813/10^8⟩
theorem cell9604_ok : cell9604.linearCheck = true ∨ cell9604.check = true :=
  Or.inl (by decide +kernel)

def cell9605 : QuadraticCell :=
  ⟨24, ![9, 9, 11, 12, 13], ![228, 228, 276, 300, 324], 13089970/10^8, 359184228/10^8⟩
theorem cell9605_ok : cell9605.linearCheck = true ∨ cell9605.check = true :=
  Or.inl (by decide +kernel)

def cell9606 : QuadraticCell :=
  ⟨24, ![9, 9, 11, 13, 13], ![228, 228, 276, 324, 324], 13089970/10^8, 347510892/10^8⟩
theorem cell9606_ok : cell9606.linearCheck = true ∨ cell9606.check = true :=
  Or.inl (by decide +kernel)

def cell9607 : QuadraticCell :=
  ⟨24, ![9, 9, 12, 12, 12], ![228, 228, 300, 300, 300], 13089970/10^8, 365557094/10^8⟩
theorem cell9607_ok : cell9607.linearCheck = true ∨ cell9607.check = true :=
  Or.inl (by decide +kernel)

def cell9608 : QuadraticCell :=
  ⟨24, ![9, 9, 12, 12, 13], ![228, 228, 300, 300, 324], 13089970/10^8, 354028328/10^8⟩
theorem cell9608_ok : cell9608.linearCheck = true ∨ cell9608.check = true :=
  Or.inl (by decide +kernel)

def cell9609 : QuadraticCell :=
  ⟨24, ![9, 9, 12, 13, 13], ![228, 228, 300, 324, 324], 13089970/10^8, 344097504/10^8⟩
theorem cell9609_ok : cell9609.linearCheck = true ∨ cell9609.check = true :=
  Or.inl (by decide +kernel)

def cell9610 : QuadraticCell :=
  ⟨24, ![9, 9, 13, 13, 13], ![228, 228, 324, 324, 324], 13089970/10^8, 335906377/10^8⟩
theorem cell9610_ok : cell9610.linearCheck = true ∨ cell9610.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell9600, cell9601, cell9602, cell9603, cell9604, cell9605, cell9606, cell9607, cell9608, cell9609, cell9610]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9600_ok
  · exact cell9601_ok
  · exact cell9602_ok
  · exact cell9603_ok
  · exact cell9604_ok
  · exact cell9605_ok
  · exact cell9606_ok
  · exact cell9607_ok
  · exact cell9608_ok
  · exact cell9609_ok
  · exact cell9610_ok

def groups : List (List QuadraticCell) := [part0]
theorem all_physical (c : QuadraticCell) (h : c ∈ groups.flatten) (θ : Fin 5 → ℝ)
    (hθ : ∀ i, |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level) :
    Complex.normSq (1 + ∑ i, TaoQuadratic.rot (θ i)) ≠ 6 := by
  apply c.physical_either _ θ hθ
  obtain ⟨g, hg, hc⟩ := List.mem_flatten.mp h
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl
  · exact part0_ok c hc
run_cmd
  for ax in (← Lean.collectAxioms ``all_physical) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the physical profile batch: {ax}"
end Profiles24_9600_9611
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles24_9600_9611.all_physical
