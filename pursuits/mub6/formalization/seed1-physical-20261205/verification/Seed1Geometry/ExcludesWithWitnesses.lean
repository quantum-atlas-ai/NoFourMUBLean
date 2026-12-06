import Seed1Geometry.CoverAtPublished
import KernelAtlas.X.SC175.UpperPairs.Stage
import KernelAtlas.Seed1Check.PhysicalColor.Six
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Geometry
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

private theorem label_count : NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.labs2.length = 783 := by decide +kernel

/-- The actual ranked graph excludes a compatible pair of six-cliques. -/
theorem noTwo : NoTwoCliques
    (fun b d : Fin NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.labs2.length => (NoFourMUBs.KernelAtlas.Seed1Check.PhysicalColor.orth b).testBit d = true)
    (fun b d : Fin NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.labs2.length => (NoFourMUBs.KernelAtlas.Seed1Check.PhysicalColor.cross b).testBit d = true) := by
  rintro ⟨A, B, _, _, orthA, orthB, crossAB⟩
  let e : Fin 6 ≃ I6 := (finSumFinEquiv (m := 3) (n := 3)).symm
  let vertex (j : Fin NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.labs2.length) : Fin 783 := Fin.cast label_count j
  apply NoFourMUBs.KernelAtlas.Seed1Check.PhysicalColor.no_two_six
  refine ⟨fun i => vertex (A (e i)), fun i => vertex (B (e i)), ?_, ?_, ?_⟩
  · intro i j ne
    exact orthA (e i) (e j) (fun eqn => ne (e.injective eqn))
  · intro i j ne
    exact orthB (e i) (e j) (fun eqn => ne (e.injective eqn))
  · intro i j
    exact crossAB (e i) (e j)

/-- At the released seed1 affine ball, remaining explicit obligations are
the finite windows and exact ordered physical pair witnesses. -/
theorem excludes_with_witnesses
    (hsubs : ∀ c1 ∈ NoFourMUBs.KernelAtlas.Seed1Check.L1, ∀ c2 ∈ NoFourMUBs.KernelAtlas.Seed1Check.L2, ∃ hs,
      subL NoFourMUBs.KernelAtlas.Seed1Check.cfg NoFourMUBs.KernelAtlas.Seed1Precision96.t2cfg (leafLH NoFourMUBs.KernelAtlas.Seed1Precision96.labs2 NoFourMUBs.KernelAtlas.Seed1Precision96.labT2 783)
        c1 c2 NoFourMUBs.KernelAtlas.Seed1Check.L3 NoFourMUBs.KernelAtlas.Seed1Check.L4 NoFourMUBs.KernelAtlas.Seed1Check.L5 hs = true)
    (hed : ∀ b d : Fin NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.labs2.length, b ≤ d → ∃ o u : Nat,
      NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.decision NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.pq NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.t2cfg NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tq2
        NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.labs2 NoFourMUBs.KernelAtlas.Seed1Check.PhysicalColor.orth NoFourMUBs.KernelAtlas.Seed1Check.PhysicalColor.cross b d o u = true)
    {δ : RMat6} (hδ : Admissible (Tmat NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.t2cfg.tc NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tq2)
      ((rPublished : ℝ)/(2*Real.pi)) ((nPublished : ℝ)/(2*Real.pi))
      ((colPublished : ℝ)/(2*Real.pi)) ((fullPublished : ℝ)/(2*Real.pi)) δ) :
    ¬ QuartetEdge (E ((1/(2*Real.pi)) • Pmat NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.pq + δ)) := by
  have k0 : 0 ≤ (NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.pq.Kbar : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  exact (NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.stage_from_ordered (cover_at_published hsubs)
    ordinary_parameters tangent_parameters table_ok (by decide +kernel) (by decide +kernel)
    hed noTwo k0 source_op le_rfl bounds.2.2.1 bounds.2.2.2 bounds.1 bounds.2.1).excludes hδ

#print axioms noTwo
#print axioms excludes_with_witnesses
run_cmd do
  for decl in [``noTwo, ``excludes_with_witnesses] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.Seed1Geometry
