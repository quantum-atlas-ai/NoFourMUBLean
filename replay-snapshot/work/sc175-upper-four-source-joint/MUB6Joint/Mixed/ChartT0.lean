import MUB6Joint.Mixed.AffineCertificate
import MUB6Joint.Mixed.RecordFree
import MUB6Joint.Mixed.PhysicalAffineCap
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.AffineCaps
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.SeedAtlas (Cap)
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer

/-- The radius, affine coordinates, and orientation of a rational transfer
endpoint agree with the corresponding real certificate. -/
structure RealizesChart (a : RationalChart) (s : Mixed.SeedBallCert) : Prop where
  radius : s.r = (a.radius : ℝ)
  phase : ∀ w i, s.θ w i = (a.center i : ℝ) + ∑ j, (a.frame i j : ℝ) * w j
  orient : (s.o : ℤ) = a.orientation

/-- The affine exclusion certificate preserves the chart data of its source row. -/
theorem realizes_affine (a : RationalChart) (s : SourceRow) (exclude : s.AffineExclusion)
    (matched : s.Matched) (hr : s.entry.2.val.radius = a.radius)
    (hc : ∀ i, s.theta i = a.center i) (hf : ∀ i j, s.frame i j = a.frame i j)
    (ho : (s.orient : ℤ) = a.orientation) : RealizesChart a (s.ofAffine exclude matched) where
  radius := congrArg (fun q : ℚ => (q : ℝ)) hr
  phase w i := by
    change (s.theta i : ℝ) + (∑ j, (s.frame i j : ℝ) * w j) = _
    simp only [hc, hf]
  orient := ho

/-- An original T0 cap supplies an atlas boundary target whenever both
endpoint certificates realize the exact published coordinate data. -/
theorem t0_holds {σ : Type} (S : σ → Mixed.SeedBallCert) (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    {src dst : σ} {a : ChartedEntry} (valid : a.Valid) {c : Cap} (named : NamesCap a c)
    (source : RealizesChart a.sourceChart (S src)) (target : RealizesChart a.targetChart (S dst))
    {w : Fin 4 → ℝ} (sphere : wnorm w = (S src).r) (hit : c.Hits (S src).r w) :
    SeedTargetEHolds S Mixed.noRecords E src (.seed (.t0 dst a.winding)) w := by
  rw [source.radius] at hit
  obtain ⟨u, hu, phase⟩ := physical_interior valid named (sphere.trans source.radius) hit
  simp only [SeedTargetEHolds]
  refine ⟨?_, u, ?_, ?_⟩
  · apply Units.ext
    exact target.orient.trans (valid.1.symm.trans source.orient.symm)
  · rw [target.radius]
    exact hu
  · funext i
    simpa only [target.phase, source.phase, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using phase i

#print axioms realizes_affine
#print axioms t0_holds
run_cmd do
  for decl in [``realizes_affine, ``t0_holds] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.AffineCaps
