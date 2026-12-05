import MUB6Joint.SideSigns.Cap2346PhysicalReadback
import MUB6Joint.SideSigns.Cap2346MixedTarget
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.SideSigns.Cap2346Sides
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346 (caps)
open MUB6Joint.PilotBox
open MUB6Joint.PilotBox.Cap2346AffineResidual (sourceRadius radius_pos)
open MUB6Joint.MixedFourier.ChartRows.Group08 (row2711)
open GramContinuation (Phase)
open PhysicalNormalMap (Parameters)

/-- The physical continuation on the original first cap enters the installed target chart 2711. -/
theorem physical_cap1
    (control : ∀ H : Matrix (Fin 6) (Fin 6) ℂ,
      (∀ i j, (box MUB6Joint.PilotBox.Seed2346.tables (1/2^26) i j).Mem (H i j)) →
      FrobeniusPhysicalBall2346.CenterJets H)
    (exclude : row2711.AffineExclusion) (matched : row2711.Matched)
    (w : Fin 4 → ℝ) (sphere : ∑ i, (w i)^2 = sourceRadius^2)
    (hit : (caps 1).Hits sourceRadius w) :
    ∃ Q : Phase, Hadamard6.IsHadamard (phaseMat (nativePhase Q)) ∧ InTube Q w ∧
      Mixed.SeedInterior (row2711.ofAffine exclude matched) (gfun 0 (phaseMat (nativePhase Q))) := by
  obtain ⟨Q,had,affine,_,_,inside⟩ := physical_coordinates control w sphere hit
  let p : Parameters := WithLp.toLp 2 w
  have norm_p : ‖p‖ ≤ sourceRadius := by
    apply (sq_le_sq₀ (norm_nonneg _) radius_pos.le).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sphere.le
  have direction (i : Fin 4) : |w i| ≤ (Group00.seed2346.radius : ℝ) :=
    (PiLp.norm_apply_le p i).trans norm_p
  exact ⟨Q,had,affine,enters_2711 exclude matched Q w direction affine had inside⟩

#print axioms physical_cap1
run_cmd do
  for ax in ← Lean.collectAxioms ``physical_cap1 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.SideSigns.Cap2346Sides
