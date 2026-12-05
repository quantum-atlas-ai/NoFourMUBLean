module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PublishedFlat.Physical
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalNormalMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Matrix

/-!
# An actual physical completion through the first source center

The analytic side branches pass through both actual seed tubes. Composing with the source parameter map gives a continuous matrix at zero that satisfies all Hadamard conditions on a neighborhood.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

section

open Matrix Filter Metric
open scoped Topology
namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Physical
open QatlibOpenQuestions.MUB6.SeedSide
open SideGram Neighborhood.Seed0 Orientation
open SideGerm (Parameter)
open ForcedCompletion.Seed0 (joinBlocks splitIndices actualH)

noncomputable def whole (t : Parameter) (h v : Space) : Matrix (Fin 6) (Fin 6) ℂ :=
  joinBlocks (E t) (B h) (C v) (ForcedCompletion.forced (B h) (C v) (E t))

private theorem cB : Continuous B := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [B,sideMatrix,phase] <;> fun_prop

private theorem cE : Continuous E := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [E,phaseMatrix,seedPhases,cis] <;> fun_prop

set_option maxHeartbeats 1000000 in
theorem whole_continuous {t : Parameter} {h v : Parameter→Space}
    (ch : ContinuousAt h t) (cv : ContinuousAt v t) (bdet : (B (h t)).det≠0) :
    ContinuousAt (fun θ => whole θ (h θ) (v θ)) t := by
  have cb : ContinuousAt (fun θ => B (h θ)) t := cB.continuousAt.comp ch
  have cyc : Continuous C := cB.matrix_transpose
  have cc : ContinuousAt (fun θ => C (v θ)) t := cyc.continuousAt.comp cv
  have ce : ContinuousAt E t := cE.continuousAt
  have ceh : ContinuousAt (fun θ => (E θ)ᴴ) t := cE.matrix_conjTranspose.continuousAt
  have cbh : ContinuousAt (fun θ => (B (h θ))ᴴ) t :=
    cB.matrix_conjTranspose.continuousAt.comp ch
  have nz : ((B (h t))ᴴ).det≠0 := by simpa only [Matrix.det_conjTranspose,ne_eq,star_eq_zero] using bdet
  have iv : ContinuousAt Inv.inv ((B (h t))ᴴ) := continuousAt_matrix_inv _ (by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ nz)
  have cbi : ContinuousAt (fun θ => ((B (h θ))ᴴ)⁻¹) t :=
    iv.comp (f := fun θ : Parameter => (B (h θ))ᴴ) cbh
  have cd : ContinuousAt (fun θ => ForcedCompletion.forced (B (h θ)) (C (v θ)) (E θ)) t :=
    ((cc.mul ceh).mul cbi).neg
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  change ContinuousAt (fun θ => (Matrix.fromBlocks (E θ) (B (h θ)) (C (v θ))
    (ForcedCompletion.forced (B (h θ)) (C (v θ)) (E θ))) (splitIndices i) (splitIndices j)) t
  cases e : splitIndices i with
  | inl i => cases f : splitIndices j with
    | inl j => exact (continuous_apply_apply i j).continuousAt.comp ce
    | inr j => exact (continuous_apply_apply i j).continuousAt.comp cb
  | inr i => cases f : splitIndices j with
    | inl j => exact (continuous_apply_apply i j).continuousAt.comp cc
    | inr j => exact (continuous_apply_apply i j).continuousAt.comp cd

theorem actual_parameter_germ :
    ∃ h v : PhysicalNormalMap.Parameters → Space,
      h 0∈closedBall (rationalPoint Center.Seed0.horizontalCenter) Center.Seed0.horizontal.ε ∧
      v 0∈closedBall (rationalPoint Center.Seed0.verticalCenter) Center.Seed0.vertical.ε ∧
      ContinuousAt (fun p => whole (physicalSeed (fun i => p i)) (h p) (v p)) 0 ∧
      ∀ᶠ p in 𝓝 (0:PhysicalNormalMap.Parameters),
        let m := whole (physicalSeed (fun i => p i)) (h p) (v p)
        (∀ i j, ‖m i j‖=1) ∧ m*mᴴ=(6:ℂ) • 1 := by
  obtain ⟨h,v,ha,va,h0,v0,flat⟩ := actual_local_flat_germ
  let θ (p : PhysicalNormalMap.Parameters) : Parameter := physicalSeed (fun i => p i)
  have θ0 : θ 0=SideGerm.sourceTheta := by ext i; simp [θ,physicalSeed,SideGerm.sourceTheta]
  have θc : Continuous θ := by
    apply continuous_pi
    intro i
    simp only [θ,physicalSeed]
    fun_prop
  have tend : Tendsto θ (𝓝 0) (𝓝 SideGerm.sourceTheta) := by rw [←θ0]; exact θc.continuousAt.tendsto
  have cbd := (Orientation.Seed0.horizontal_orientation _ h0).1
  have wholec := whole_continuous ha.continuousAt va.continuousAt cbd
  refine ⟨h ∘ θ,v ∘ θ,?_,?_,?_,?_⟩
  · simpa only [Function.comp_apply,θ0] using h0
  · simpa only [Function.comp_apply,θ0] using v0
  · change Tendsto (fun p => whole (θ p) (h (θ p)) (v (θ p))) (𝓝 0)
      (𝓝 (whole (θ 0) (h (θ 0)) (v (θ 0))))
    rw [θ0]
    exact wholec.tendsto.comp tend
  · exact tend flat

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Physical

end
