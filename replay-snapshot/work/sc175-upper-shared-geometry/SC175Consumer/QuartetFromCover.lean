import SC175Consumer.StageFromCheckedCover
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- The released SC175 graph excludes quartets on every admissible
perturbation once the released phase covering has been instantiated. -/
theorem quartet_of_cover (parameters : T2ParOK cfg pq t2cfg tq2)
    (cover : ∀ β : I6 → ℝ, β j0 = 0 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
      Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β)
    (Δ : RMat6) (inside : Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar Δ) :
    ¬ QuartetEdge (E ((1 / (2 * Real.pi)) • Pmat tab.pq + Δ)) :=
  StageCCert.excludes (stage_from_cover parameters cover) inside

#print axioms quartet_of_cover
run_cmd do
  for ax in ← Lean.collectAxioms ``quartet_of_cover do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
