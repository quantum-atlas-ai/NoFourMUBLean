import SC175Consumer.OperatorEntries.Entry00
import SC175Consumer.OperatorEntries.Entry01
import SC175Consumer.OperatorEntries.Entry02
import SC175Consumer.OperatorEntries.Entry03
import SC175Consumer.OperatorEntries.Entry04
import SC175Consumer.OperatorEntries.Entry05
import SC175Consumer.OperatorEntries.Entry10
import SC175Consumer.OperatorEntries.Entry11
import SC175Consumer.OperatorEntries.Entry12
import SC175Consumer.OperatorEntries.Entry13
import SC175Consumer.OperatorEntries.Entry14
import SC175Consumer.OperatorEntries.Entry15
import SC175Consumer.OperatorEntries.Entry20
import SC175Consumer.OperatorEntries.Entry21
import SC175Consumer.OperatorEntries.Entry22
import SC175Consumer.OperatorEntries.Entry23
import SC175Consumer.OperatorEntries.Entry24
import SC175Consumer.OperatorEntries.Entry25
import SC175Consumer.OperatorEntries.Entry30
import SC175Consumer.OperatorEntries.Entry31
import SC175Consumer.OperatorEntries.Entry32
import SC175Consumer.OperatorEntries.Entry33
import SC175Consumer.OperatorEntries.Entry34
import SC175Consumer.OperatorEntries.Entry35
import SC175Consumer.OperatorEntries.Entry40
import SC175Consumer.OperatorEntries.Entry41
import SC175Consumer.OperatorEntries.Entry42
import SC175Consumer.OperatorEntries.Entry43
import SC175Consumer.OperatorEntries.Entry44
import SC175Consumer.OperatorEntries.Entry45
import SC175Consumer.OperatorEntries.Entry50
import SC175Consumer.OperatorEntries.Entry51
import SC175Consumer.OperatorEntries.Entry52
import SC175Consumer.OperatorEntries.Entry53
import SC175Consumer.OperatorEntries.Entry54
import SC175Consumer.OperatorEntries.Entry55

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.EntryOperator
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- Assemble all 36 entry enclosures in the original Taylor grid check. -/
theorem grid : epB tabN = true := by
  change allI6 (fun j => allI6 (entry tabN j)) = true
  simp only [allI6,
    entry00, entry01, entry02, entry03, entry04, entry05, entry10, entry11, entry12, entry13, entry14, entry15,
    entry20, entry21, entry22, entry23, entry24, entry25, entry30, entry31, entry32, entry33, entry34, entry35,
    entry40, entry41, entry42, entry43, entry44, entry45, entry50, entry51, entry52, entry53, entry54, entry55, Bool.and_self]

/-- The original centre residual test, with its original error budget. -/
theorem e0OK_ : e0OK tabN e0q = true := by
  unfold e0OK
  rw [grid]
  decide +kernel


/-- The published Fourier center satisfies the operator bound with its original rational upper bound. -/
theorem source_op (z : I6 → ℂ) :
    cnorm (Qop ((1 / (2 * Real.pi)) • Pmat tab.pq) z) ≤ (pq.Kbar:ℝ) * cnorm z := by
  have eq : tabN.pq = tab.pq := by funext i j; rfl
  rw [← eq]
  exact opnorm_sound e0OK_ (by decide +kernel : 1 + e0q/4 ≤ pq.Kbar^2)
    (by decide +kernel : 0 ≤ pq.Kbar) z

#print axioms source_op
run_cmd do
  for ax in ← Lean.collectAxioms ``source_op do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.EntryOperator
