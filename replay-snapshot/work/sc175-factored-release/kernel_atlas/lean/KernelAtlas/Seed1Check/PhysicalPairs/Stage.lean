import KernelAtlas.Seed1Check.PhysicalPairs.Rows.All
import KernelAtlas.Seed1Check.PhysicalColor.Six
import KernelAtlas.X.SC175.UpperPairs.Stage
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas


open Hadamard6 NoFourMUBs NoFourMUBs.StageC
open NoFourMUBs.KernelAtlas.Seed1Check.PhysicalColor (orth cross no_two_six)
open NoFourMUBs.KernelAtlas.X.SC175.UpperPairs (stage_from_ordered)

private theorem label_count : labs2.length = 783 := by decide +kernel

/-- The ranked graph excludes two compatible orthogonal cliques on the
physical label type used by the original SeedAtlas checker. -/
theorem noTwo : NoTwoCliques (fun b d : Fin labs2.length => (orth b).testBit d = true)
    (fun b d : Fin labs2.length => (cross b).testBit d = true) := by
  rintro ⟨A, B, _, _, orthA, orthB, crossAB⟩
  let e : Fin 6 ≃ I6 := (finSumFinEquiv (m := 3) (n := 3)).symm
  let vertex (j : Fin labs2.length) : Fin 783 := Fin.cast label_count j
  apply no_two_six
  refine ⟨fun i => vertex (A (e i)), fun i => vertex (B (e i)), ?_, ?_, ?_⟩
  · intro i j ne
    exact orthA (e i) (e j) (fun eqn => ne (e.injective eqn))
  · intro i j ne
    exact orthB (e i) (e j) (fun eqn => ne (e.injective eqn))
  · intro i j
    exact crossAB (e i) (e j)

/-- The continuous phase-window coverage data and center bounds complete
the Stage C certificate with the same checked physical radii and labels. -/
def stage {L1 L2 L3 L4 L5 : List CT} {rH n r rF K : ℝ}
    (cover : ∀ β : I6 → ℝ, β j0 = 0 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
      Covered (Pmat tab.pq) (Tmat t2cfg.tc tq2) rH n r rF cfg.W0 (leafL labs2) β)
    (parameters : ParOK cfg pq) (tangent : T2ParOK cfg pq t2cfg tq2)
    (table : tabB tab cfg pq L1 L2 L3 L4 L5 = true)
    (hK0 : 0 ≤ K) (hK : ∀ z, cnorm (Qop ((1 / (2 * Real.pi)) • Pmat tab.pq) z) ≤ K * cnorm z)
    (hKb : K ≤ pq.Kbar) (hr : r ≤ pq.rbar) (hrF : rF ≤ pq.rFbar)
    (hrH : rH ≤ tq2.rHbar) (hn : n ≤ tq2.nbar) :
    StageCCert ((1 / (2 * Real.pi)) • Pmat tab.pq) (Tmat t2cfg.tc tq2) rH n r rF :=
  stage_from_ordered cover parameters tangent table (by decide +kernel) (by decide +kernel)
    (ordered_of_rows all_pairs) noTwo hK0 hK hKb hr hrF hrH hn

#print axioms stage
run_cmd do
  for ax in ← Lean.collectAxioms ``stage do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
