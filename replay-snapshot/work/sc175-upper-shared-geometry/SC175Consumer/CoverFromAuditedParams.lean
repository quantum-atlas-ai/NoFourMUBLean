import KernelAtlas.SC175Replay.LabelChecks
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.Tangent2L
import SC175Consumer.PublishedOperator
import SC175Consumer.NextFive
import Lean.Elab.Tactic.BuiltinTactic
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace NoFourMUBs.KernelAtlas.X.SC175.AuditCover
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- Reuse the Lean-checked tangent parameter certificate from the original five-window replay. -/
theorem parameter_check : T2ParOK cfg pq t2cfg tq2 := by
  run_tac
    Lean.Elab.Tactic.closeMainGoalUsing `parameter_check fun _ _ => do
      let name := Lean.mkPrivateNameCore `SC175Consumer.NextFive
        `NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.NextFive.params
      return Lean.mkConst name

private theorem nonnegative_bar : 0 ≤ pq.Kbar := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, bound, _⟩ := parOK
  exact bound

/-- Recover continuous coverage of every phase from the released root checks. -/
theorem cover_from_checks
    (hsubs : ∀ c1 ∈ L1, ∀ c2 ∈ L2, ∃ hs, subL cfg t2cfg (leafLH labs2 labT2 408) c1 c2 L3 L4 L5 hs = true)
    {rH n r rF K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z, cnorm (Qop ((1 / (2 * Real.pi)) • Pmat tab.pq) z) ≤ K * cnorm z)
    (hKb : K ≤ pq.Kbar) (hr : r ≤ pq.rbar) (hrF : rF ≤ pq.rFbar) (hrH : rH ≤ tq2.rHbar) (hn : n ≤ tq2.nbar) :
    ∀ β : I6 → ℝ, β j0 = 0 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
      Covered (Pmat tab.pq) (Tmat tcfg2 tq2) rH n r rF cfg.W0 (leafL labs2) β := by
  obtain ⟨hW, h1, h2, h3, h4, h5⟩ := tabB_spec tabOK
  obtain ⟨r1, r2, r3, r4, r5⟩ := rootsOK
  exact topL_sound parOK parameter_check hW hK0 hK hKb hr hrF hrH hn (leafLH labs2 labT2 408) (leafL labs2) (leafLH_imp labs2 labT2 408 ReplayLabels.all_labels)
    h1 h2 h3 h4 h5 r1 r2 r3 r4 r5 hsubs

/-- The full SC175 phase cover at the published operator and four radii. -/
theorem covered_at_bars
    (hsubs : ∀ c1 ∈ L1, ∀ c2 ∈ L2, ∃ hs, subL cfg t2cfg (leafLH labs2 labT2 408) c1 c2 L3 L4 L5 hs = true) :
    ∀ β : I6 → ℝ, β j0 = 0 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
      Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β :=
  cover_from_checks hsubs (Rat.cast_nonneg.mpr nonnegative_bar) NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.SourceOperator.source_op
    le_rfl le_rfl le_rfl le_rfl le_rfl

#print axioms parameter_check
#print axioms covered_at_bars
run_cmd do
  for ax in ← Lean.collectAxioms ``covered_at_bars do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.AuditCover
