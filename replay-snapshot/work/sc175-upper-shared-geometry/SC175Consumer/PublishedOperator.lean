import KernelAtlas.X.SC175.T2Data
import KernelAtlas.E0K
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.SourceOperator
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

noncomputable def tabN : Tab where
  p := 64
  nT := 60
  EUL := []
  EPL := [[(18446744073709551616, 0), (18446744073709551616, 0), (18446744073709551616, 0), (18446744073709551616, 0), (18446744073709551616, 0), (18446744073709551616, 0)], [(18446744073709551616, 0), (9223372036854775808, -15975348984942515102), (-9223372036854775808, -15975348984942515102), (-18446744073709551616, 0), (-9223372036854775808, 15975348984942515102), (9223372036854775808, 15975348984942515102)], [(18446744073709551616, 0), (-9223372036854775808, -15975348984942515102), (-9223372036854775808, 15975348984942515102), (18446744073709551616, 0), (-9223372036854775808, -15975348984942515102), (-9223372036854775808, 15975348984942515102)], [(18446744073709551616, 0), (-18446744073709551616, 0), (18446744073709551616, 0), (-18446744073709551616, 0), (18446744073709551616, 0), (-18446744073709551616, 0)], [(18446744073709551616, 0), (-9223372036854775808, 15975348984942515102), (-9223372036854775808, -15975348984942515102), (18446744073709551616, 0), (-9223372036854775808, 15975348984942515102), (-9223372036854775808, -15975348984942515102)], [(18446744073709551616, 0), (9223372036854775808, 15975348984942515102), (-9223372036854775808, 15975348984942515102), (-18446744073709551616, 0), (-9223372036854775808, -15975348984942515102), (9223372036854775808, -15975348984942515102)]]
  PqL := tab.PqL
  epsU := 0
  epsP := ((1 : ℚ) / 1099511627776)

noncomputable def e0q : ℚ := ((73 : ℚ) / 1099511627776)

theorem e0OK_ : e0OK tabN e0q = true := by decide +kernel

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
end NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.SourceOperator
