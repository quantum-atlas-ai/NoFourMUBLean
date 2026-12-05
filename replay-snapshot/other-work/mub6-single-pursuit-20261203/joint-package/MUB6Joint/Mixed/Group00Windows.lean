import MUB6Joint.Mixed.FourierGroup00Bounds
import KernelAtlas.X.SC175.PilotPlacement
import KernelAtlas.X.SC175.PilotSlabBars
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Place a genuine Hadamard from each of the four source enclosures in the published SC175 admissible set. -/
theorem group00_admissible (i : Fin 4) :
    let s := (Group00.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ),
      wnorm w ≤ (s.radius:ℝ) → frob (Q-center s-tang (dirs s) w-wind N) ≤ (s.normal:ℝ) →
      Hadamard6.IsHadamard (phaseMat Q) →
      ∃ Δ : RMat6, Equivalent (phaseMat Q) (E ((1/(2*Real.pi)) • Pmat tab.pq + Δ)) ∧
        Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar Δ := by
  dsimp only
  intro Q N w hw hn had
  obtain ⟨Z,M,link,near⟩ := group00_near i Q N w hw hn
  have windEq := NoFourMUBs.X.equivalent_wind Z M
  obtain ⟨Δ,placed,ad⟩ := PilotPlacement.at_radius (hor_isHorizontal _) near
    (isHadamard_of_equivalent (equivalent_symm windEq) (isHadamard_of_equivalent link had))
  exact ⟨Δ,equivalent_trans (equivalent_trans link (equivalent_symm windEq)) placed,ad⟩

/-- A point of a certified root window is rejected for the actual perturbation, or lies in a bin carried by an original label. -/
def RayClassified (Δ : RMat6) (β : I6 → ℝ) : Prop :=
  ∃ (u : I6 → ℝ) (a : ℝ), u j0 = 0 ∧ 0 ≤ a ∧ (∀ j, |β j-u j| ≤ a) ∧
    (LeafRej ((1/(2*Real.pi)) • Pmat tab.pq) Δ u a ∨ ∃ L ∈ labs2,
      ∀ x : I6 → ℝ, ∑ j, x j = 0 → ∑ j, x j^2 ≤ 29/6*a^2 → InLabel L.v L.s (fun j => e (u j+x j)))

/-- On four certified phase windows classify rays against a representative of the very same input Hadamard. -/
theorem group00_windows (i : Fin 4) :
    let s := (Group00.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ),
      wnorm w ≤ (s.radius:ℝ) → frob (Q-center s-tang (dirs s) w-wind N) ≤ (s.normal:ℝ) →
      Hadamard6.IsHadamard (phaseMat Q) →
      ∃ Δ : RMat6, Equivalent (phaseMat Q) (E ((1/(2*Real.pi)) • Pmat tab.pq + Δ)) ∧
        ∀ (k : Fin 4) (β : I6 → ℝ), β j0 = 0 → |β m1-T1_0.k/192| ≤ 2^3/192 →
          |β m2-(PilotSlabs.second k).k/192| ≤ 2^3/192 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) → RayClassified Δ β := by
  dsimp only
  intro Q N w hw hn had
  obtain ⟨Δ,eqv,ad⟩ := group00_admissible i Q N w hw hn had
  refine ⟨Δ,eqv,?_⟩
  intro k β zero one two cube
  obtain ⟨u,a,hu,ha,hit,choice⟩ := PilotSlabs.covered_at_bars k β zero one two cube
  refine ⟨u,a,hu,ha,hit,?_⟩
  rcases choice with rej | ⟨t1,t2,t3,t4,t5,rfl,rfl,leaf⟩
  · exact Or.inl (rej Δ ad)
  · obtain ⟨lab,mem,hx⟩ := leafL_sound labs2OK leaf
    exact Or.inr ⟨lab,mem,fun x z b => hx x z b⟩

#print axioms group00_admissible
run_cmd do
  for ax in ← Lean.collectAxioms ``group00_admissible do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

#print axioms group00_windows
run_cmd do
  for ax in ← Lean.collectAxioms ``group00_windows do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier
