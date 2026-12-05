import MUB6Joint.Mixed.SeedWithMethod
import MUB6Joint.Mixed.FourierChecked
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2 Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.TangentGram (Frame)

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
