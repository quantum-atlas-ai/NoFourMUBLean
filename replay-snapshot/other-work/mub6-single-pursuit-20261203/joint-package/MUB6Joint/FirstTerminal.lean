import MUB6Joint.LeafGeometry
import MUB6Joint.Seed0TerminalCatalog
import Lean.Util.CollectAxioms

/-! The positive Stage C leaf alternative for all retained terminal bins of seed zero. -/

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.FirstTerminal
open Hadamard6 NoFourMUBs.StageC
open QatlibOpenQuestions.MUB6 StageCTerminal StageCTerminal.Seed0_0_741
open Seed0Support (label)

set_option maxRecDepth 8192 in
/-- All published graph vertices satisfy the Stage C small-radius field. -/
theorem small (i : Fin 741) : ((label i).radius : ℝ) < 1/10 := by
  have all : ∀ v : Fin 741, (label v).radius < 1/10 := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr (all i)

/-- For every actual surviving terminal bin, every centered real perturbation belongs
to one of the same 741 physical graph labels used by the exclusion proof. -/
theorem covered (u : ℕ) (mem : u ∈ owners.flatMap (fun p => p.1.bins)) :
    ∃ i : Fin 741, ((label i).radius : ℝ) < 1/10 ∧
      ∀ x : I6 → ℝ, ∑ j, x j = 0 → ∑ j, (x j)^2 ≤ 29/6*(1/192:ℝ)^2 →
        InLabel (fun j => phase (label i).center (finSumFinEquiv j)) (label i).radius
          (fun j => e (phase u (finSumFinEquiv j) + x j)) := by
  obtain ⟨l,i,ok,hu,center,radius⟩ := source_owner u mem
  refine ⟨i, ?_⟩
  rw [←center, ←radius]
  exact LeafGeometry.kept l ok u hu

#print axioms covered
run_cmd do
  for name in #[``covered, ``small] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.FirstTerminal
