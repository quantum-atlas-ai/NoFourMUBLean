import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSpecifiedSides
import NoFourMUBs.OQ.PublishedSpecifiedSideCompletion
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix Metric Filter Hadamard6
open NoFourMUBs.Step2 NoFourMUBs.L1 NoFourMUBs.SeedAtlas NoFourMUBs.Side
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.SeedSide
open SideGram SideGerm SpecifiedSides
open scoped Topology

namespace QatlibOpenQuestions.MUB6.SeedAtlas.NativeSpecifiedSides

def seed (θ : Parameter) : Seed := fun i => Circle.exp (θ i)

theorem specified_is_hadamard {θ : Parameter} {h v : Space} (w : Witness θ h v) :
    let H := completion (Em (seedVec (seed θ))) (B h) (C v)
    IsHadamard H ∧ 0<NoFourMUBs.Step2.seedR (seed θ) ∧ MatchedO 1 (seed θ) H := by
  obtain ⟨eu,fu,ev,fv,⟨hs,ht,hr⟩,⟨vs,vt,vr⟩,ho,vo⟩ := w
  let a := firstRow h
  let b := secondRow h
  let c := firstRow v
  let d := secondRow v
  have native := positiveMatched_of_specified_side_triples (seed θ) a b c d
    eu fu ev fv hs ht hr vs vt vr ho vo
  simpa only [actual_sideMat, C, SpecifiedSides.sideMat, NoFourMUBs.L1.sideMat, a,b,c,d] using native

theorem native_seed0_full_completion :
    ∃ h v : Space, h∈closedBall (rationalPoint Center.Seed0.horizontalCenter) Center.Seed0.horizontal.ε ∧
      v∈closedBall (rationalPoint Center.Seed0.verticalCenter) Center.Seed0.vertical.ε ∧
      (∀ i j, ‖ForcedCompletion.Seed0.actualH h v i j‖=1) := by
  obtain ⟨h,v,hb,vb,_,_,w⟩ := specified_center_in_boxes
  refine ⟨h,v,hb,vb,?_⟩
  have hd := (specified_is_hadamard w).1.1
  have corner : E sourceTheta=Em (seedVec (seed sourceTheta)) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [E,phaseMatrix,seedPhases,NoFourMUBs.L1.Em,Hadamard6.corner,seedVec,seed,cis, Circle.coe_exp]
  intro i j
  have n := hd (ForcedCompletion.Seed0.splitIndices i) (ForcedCompletion.Seed0.splitIndices j)
  rw [actual_completion]
  change ‖Matrix.fromBlocks _ _ _ _ _ _‖ = 1
  rw [corner,←actual_sideMat,←actual_sideMat]
  change ‖completion (Em (seedVec (seed sourceTheta))) (B h) (C v) _ _‖=1
  rw [Complex.normSq_eq_norm_sq] at n
  nlinarith [norm_nonneg (completion (Em (seedVec (seed sourceTheta))) (B h) (C v)
    (ForcedCompletion.Seed0.splitIndices i) (ForcedCompletion.Seed0.splitIndices j))]

run_cmd
  for n in #[``specified_is_hadamard,``native_seed0_full_completion] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"
#print axioms native_seed0_full_completion

end QatlibOpenQuestions.MUB6.SeedAtlas.NativeSpecifiedSides
