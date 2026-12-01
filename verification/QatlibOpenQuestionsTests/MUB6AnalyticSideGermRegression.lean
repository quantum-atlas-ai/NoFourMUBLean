module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalGerm
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open Filter QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open SideGerm Neighborhood
open scoped Topology

example : ∃ h v : Parameter→Space, AnalyticAt ℝ h sourceTheta ∧ AnalyticAt ℝ v sourceTheta ∧
    ∀ᶠ θ in 𝓝 sourceTheta, equations θ (h θ)=0 ∧ equations (transposeSeed θ) (v θ)=0 := by
  obtain ⟨h,v,ah,av,near⟩ := first_local_branches
  exact ⟨h,v,ah,av,near.mono (fun _ a => ⟨a.1,a.2.1⟩)⟩

run_cmd
  for n in #[``joint_contDiff,``analytic_side_at,``center_side_germs,``center_analytic_tubes,``first_local_branches] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in the local analytic side germ {n}"
#print axioms first_local_branches
