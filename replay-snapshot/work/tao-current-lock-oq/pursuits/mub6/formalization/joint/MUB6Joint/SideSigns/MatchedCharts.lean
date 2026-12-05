import MUB6Joint.SideSigns.PilotNative
import MUB6Joint.Mixed.Group00Charts
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.SideSigns.Pilot
open NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2 Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open MUB6Joint.MixedFourier.Pilot

private theorem from_dephase {K : Mat6} (hK : Hadamard6.IsHadamard K) :
    RowColEquiv (dephase K) K := by
  let r := dephaseRowFactor K
  let c := dephaseColumnFactor K
  have hr (i : I6) : Complex.normSq (r i) = 1 := dephaseRowFactor_unit hK.1 i
  have hc (i : I6) : Complex.normSq (c i) = 1 := dephaseColumnFactor_unit hK.1 i
  refine ⟨fun i => star (r i),fun j => star (c j),fun i => ?_,fun j => ?_,?_⟩
  · simpa only [Complex.star_def, Complex.normSq_conj] using hr i
  · simpa only [Complex.star_def, Complex.normSq_conj] using hc j
  · intro i j
    change K i j = star (r i)*(r i*K i j*c j)*star (c j)
    calc
      _ = (star (r i)*r i)*K i j*(c j*star (c j)) := by
        have cc : c j * star (c j) = 1 := by simpa only [mul_comm (c j)] using star_mul_self_of_normSq_one (hc j)
        rw [star_mul_self_of_normSq_one (hr i),cc,one_mul,mul_one]
      _ = _ := by ring

/-- To supply C1 at these four slots it suffices to realize their leading corners by genuine
Hadamard matrices in the stated tubes. The two side signs and strictness are certified uniformly. -/
theorem chart_of_hadamards (i : Fin 4)
    (realizes : ∀ w : Fin 4 → ℝ, wnorm w ≤ ((Group00.records.get i).2.val.radius : ℝ) →
      let s := (Group00.records.get i).2.val
      let θ := fun j => ((chart i).theta j : ℝ)
      let M := (Rat.castHom ℝ).mapMatrix (chart i).frame
      ∃ Q : RMat6, ∃ N : Matrix I6 I6 ℤ, Hadamard6.IsHadamard (phaseMat Q) ∧
        leadingBlock (dephase (phaseMat Q)) = seedCorner (seedOf (θ + M.mulVec w)) ∧
        frob (Q-MixedFourier.center s-tang (MixedFourier.dirs s) w-wind N) ≤ (s.normal:ℝ)) :
    MatchedChart i := by
  have orient : (chart i).orient = 1 := by fin_cases i <;> rfl
  unfold MatchedChart MixedFourier.SourceRow.Matched
  dsimp only
  rw [entry_at, orient]
  intro w hw
  obtain ⟨Q,N,had,lead,err⟩ := realizes w hw
  have h := matches_in_tube i Q N w hw err (dephase_isHadamard had) (dephase_isDephased had.1) lead
    (from_dephase had)
  exact ⟨h.1,Q,N,h.2,err⟩

#print axioms chart_of_hadamards
end MUB6Joint.SideSigns.Pilot
