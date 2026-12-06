import NoFourMUBs.SeedAtlas.Cert
import Mathlib.Logic.Equiv.Fin.Basic
import QatlibOpenQuestions.OpenQuestions.MUB6.TangentGramBounds
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.SeedBallFrame
open Matrix NoFourMUBs Hadamard6 NoFourMUBs.SeedAtlas NoFourMUBs.StageC
open QatlibOpenQuestions.MUB6.TangentGram

private abbrev ix : I6 ≃ Fin 6 := finSumFinEquiv

/-- The exact source tangent frame transports its checked integer column and
full Gram bounds through the kernel's two-block indexing. -/
theorem bounds (f : Frame) (ok : f.check = true)
    (U : Fin 4 → RMat6)
    (entry : ∀ k i j, U k i j = (f.u (ix i) (ix j) k : ℝ)/f.den) :
    0 ≤ (f.t:ℝ)/f.den ∧ 0 ≤ (f.lam:ℝ)/f.den ∧
      (∀ (w : Fin 4 → ℝ) (i : I6), colnorm (tang U w) i ≤ ((f.t:ℝ)/f.den)*wnorm w) ∧
      (∀ w : Fin 4 → ℝ, frob (tang U w) ≤ ((f.lam:ℝ)/f.den)*wnorm w) := by
  have b := f.bounds ok
  have h (w : Fin 4 → ℝ) (i j : I6) : tang U w i j = f.tangent w (ix i) (ix j) := by
    simp [tang,Frame.tangent,Matrix.sum_apply,entry,mul_comm]
  refine ⟨b.1,b.2.1,?_,?_⟩
  · intro w i
    change Real.sqrt (∑ j, (tang U w j i)^2) ≤ ((f.t:ℝ)/f.den)*wnorm w
    simp only [h]
    rw [ix.sum_comp (fun j => (f.tangent w j (ix i))^2)]
    exact b.2.2.1 w (ix i)
  · intro w
    rw [frob_eq_sqrt]
    unfold sumsq
    simp only [h]
    have eq : (∑ i : I6, ∑ j : I6, (f.tangent w (ix i) (ix j))^2) =
        ∑ i : Fin 6, ∑ j : Fin 6, (f.tangent w i j)^2 := by
      calc
        _ = ∑ i : I6, ∑ j : Fin 6, (f.tangent w (ix i) j)^2 :=
          Finset.sum_congr rfl fun i _ => ix.sum_comp (fun j => (f.tangent w (ix i) j)^2)
        _ = _ := ix.sum_comp (fun i => ∑ j, (f.tangent w i j)^2)
    rw [eq]
    simpa only [Fintype.sum_prod_type,wnorm] using b.2.2.2 w

#print axioms bounds
run_cmd do
  for ax in ← Lean.collectAxioms ``bounds do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.SeedBallFrame
