import MUB6Joint.Mixed.FourierChecked
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2 Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.TangentGram (Frame)

/-- Insert a proved local Stage C method at its certified real parameter chart. -/
noncomputable def seedWithMethod (s : Witness) (h : s.check = true) (method : Mixed.LocalMethod (center s) (dirs s) s.radius s.normal ((s.frame.t:ℝ)/s.frame.den) ((s.frame.lam:ℝ)/s.frame.den))
    (θ : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (o : ℤˣ) (invertible : IsUnit M.det)
    (matched : ∀ w : Fin 4 → ℝ, wnorm w ≤ (s.radius : ℝ) →
      0 < seedR (seedOf (θ + M.mulVec w)) ∧
        ∃ Q : RMat6, ∃ N : Matrix I6 I6 ℤ, RepO o (seedOf (θ + M.mulVec w)) (phaseMat Q) ∧
          frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ)) :
    Mixed.SeedBallCert := by
  have ok := h
  simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨ht, hF, hc, hf⟩ := s.frame.bounds ok.1
  let e : I6 ≃ Fin 6 := finSumFinEquiv
  have entry (w : Fin 4 → ℝ) (i j : I6) :
      tang (dirs s) w i j = s.frame.tangent w (e i) (e j) := by
    simp [tang, dirs, Frame.tangent, Matrix.sum_apply, mul_comm, e]
  refine { theta0 := θ, Mth := M, o := o, P := center s, U := dirs s, r := s.radius,
           n := s.normal, t := (s.frame.t : ℝ) / s.frame.den,
           lamF := (s.frame.lam : ℝ) / s.frame.den, hMth := invertible, ht0 := ht, hF0 := hF,
           hC1 := matched, method := method, hcol := ?_, hfrob := ?_ }
  · intro w j
    change Real.sqrt (∑ i : I6, (tang (dirs s) w i j)^2) ≤ _
    simp only [entry]
    rw [Equiv.sum_comp e (fun i => (s.frame.tangent w i (e j))^2)]
    exact hc w (e j)
  · intro w
    rw [frob_eq_sqrt]
    unfold sumsq
    simp only [entry]
    rw [FourierEnclosureGeometry.sum_reindex e e (fun i j => (s.frame.tangent w i j)^2)]
    have bound := hf w
    rw [Fintype.sum_prod_type] at bound
    exact bound

/-- Install a checked Fourier enclosure as a seed of the global mixed atlas.
The original invertible chart and its matched-representative C1 statement are the geometric inputs. -/
noncomputable def checked_seed (s : Witness) (h : s.check = true) (x : XExclusion (7/40))
    (θ : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (o : ℤˣ) (invertible : IsUnit M.det)
    (matched : ∀ w : Fin 4 → ℝ, wnorm w ≤ (s.radius : ℝ) →
      0 < seedR (seedOf (θ + M.mulVec w)) ∧
        ∃ Q : RMat6, ∃ N : Matrix I6 I6 ℤ, RepO o (seedOf (θ + M.mulVec w)) (phaseMat Q) ∧
          frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ)) :
    Mixed.SeedBallCert :=
  seedWithMethod s h (checked_method s h x) θ M o invertible matched

#print axioms checked_seed
run_cmd do
  for ax in ← Lean.collectAxioms ``checked_seed do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "checked_seed uses {ax}"
end MUB6Joint.MixedFourier
