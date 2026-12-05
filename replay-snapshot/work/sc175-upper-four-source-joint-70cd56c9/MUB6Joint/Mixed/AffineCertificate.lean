import MUB6Joint.Mixed.SourceData
import MUB6Joint.Mixed.SeedWithMethod
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- A quartet exclusion on every representative in the published affine phase envelope. -/
def SourceRow.AffineExclusion (a : SourceRow) : Prop :=
  let s := a.entry.2.val
  ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ), wnorm w ≤ (s.radius : ℝ) →
    frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ) →
    ¬ QuartetEdge (phaseMat Q)

/-- Keep the original chart and install its proved affine exclusion as its local method. -/
noncomputable def SourceRow.ofAffine (a : SourceRow) (affine : a.AffineExclusion)
    (c1 : a.Matched) : Mixed.SeedBallCert :=
  seedWithMethod a.entry.2.val a.entry.2.property (Mixed.LocalMethod.ofAffine affine)
    (fun j => (a.theta j : ℝ)) ((Rat.castHom ℝ).mapMatrix a.frame) a.orient a.nonsingular c1

/-- A matched Hadamard in the original parameter ball is excluded by its mixed seed certificate. -/
theorem SourceRow.affine_excludes (a : SourceRow) (affine : a.AffineExclusion)
    (c1 : a.Matched) {K : Mat6} (had : Hadamard6.IsHadamard K) (w : Fin 4 → ℝ)
    (within : wnorm w ≤ (a.entry.2.val.radius : ℝ))
    (matched : MatchedO a.orient
      (seedOf ((fun j => (a.theta j : ℝ)) + ((Rat.castHom ℝ).mapMatrix a.frame).mulVec w)) K) :
    ¬ QuartetEdge K :=
  (a.ofAffine affine c1).excludes ⟨had, w, within, matched⟩

#print axioms SourceRow.affine_excludes
run_cmd do
  for decl in [``SourceRow.ofAffine, ``SourceRow.affine_excludes] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier
