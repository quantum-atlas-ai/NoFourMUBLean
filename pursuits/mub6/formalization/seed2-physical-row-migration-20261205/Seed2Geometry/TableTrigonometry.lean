import KernelAtlas.X.SC175.Data
import KernelAtlas.Seed2Check.PhysicalPairs.Input
import Lean.Util.CollectAxioms
import MUB6Joint.SeedReplay.Seed0002.Data
import KernelAtlas.Tangent2L
import KernelAtlas.E0K

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed2Geometry
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

open NoFourMUBs.KernelAtlas

/-- The grid exponentials are the same literal 192-entry rational table and the
same precision and error budget; only the centre-dependent EP table differs. -/
theorem eu_eq : euB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab = euB NoFourMUBs.KernelAtlas.X.SC175.tab := rfl

theorem eu_ok : euB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab = true := by
  rw [eu_eq]
  have h := NoFourMUBs.KernelAtlas.X.SC175.tabOK
  simp only [tabB, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.2

#print axioms eu_eq
#print axioms eu_ok
run_cmd do
  for decl in [``eu_eq, ``eu_ok] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

private def epRow (j : I6) : Bool :=
  allI6 fun i => decide (NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab.ep j i = cisRound (-NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab.pq j i) NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab.nT NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab.p) &&
    decide (|(-NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab.pq j i)| / (NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab.nT + 1) ≤ 1 / 2) &&
    decide (cisRem (-NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab.pq j i) NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab.nT + 1 / 2 ^ NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab.p ≤ NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab.epsP)

private theorem ep0 : epRow (.inl 0) = true := by decide +kernel
private theorem ep1 : epRow (.inl 1) = true := by decide +kernel
private theorem ep2 : epRow (.inl 2) = true := by decide +kernel
private theorem ep3 : epRow (.inr 0) = true := by decide +kernel
private theorem ep4 : epRow (.inr 1) = true := by decide +kernel
private theorem ep5 : epRow (.inr 2) = true := by decide +kernel

theorem ep_ok : epB NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tab = true := by
  change (((((epRow (.inl 0) && epRow (.inl 1)) && epRow (.inl 2)) &&
    epRow (.inr 0)) && epRow (.inr 1)) && epRow (.inr 2)) = true
  simp only [ep0,ep1,ep2,ep3,ep4,ep5, Bool.and_true]


#print axioms ep_ok
run_cmd do
  for decl in [``ep_ok] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed2Geometry
