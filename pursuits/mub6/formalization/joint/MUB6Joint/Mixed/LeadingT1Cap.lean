import MUB6Joint.Mixed.LeadingT1
import MUB6Joint.Mixed.PhysicalAffineCap

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace MUB6Joint.LeadingT1
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas (Cap)
open MUB6Joint.MixedFourier.AffineCaps (NamesCap physical_interior)

def realCenter (C : RationalChart) : Fin 4 → ℝ := fun i => (C.center i : ℝ)

def realFrame (C : RationalChart) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (C.frame i j : ℝ)

/-- A certified Gram row evaluated in the transformed source coordinates gives
the actual leading-corner T1 transfer on the physical cap. All chart, angle-map
and orientation bindings are independent of the point of that cap. -/
theorem cap_transfer {σ ρ ε : Type} (S : σ → Mixed.SeedBallCert) (A : ρ → RecordCert)
    (E : ε → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert) (j l : σ)
    (k : Fin 4) (rf rb cf cb : Equiv.Perm I3) (B : Matrix (Fin 4) (Fin 4) ℚ)
    (entries : ∀ i n, (B i n : ℝ) = angles k rf cf (Pi.single n 1) i)
    (a : ChartedEntry) (c : Cap) (valid : a.Valid) (named : NamesCap a c)
    (ho : (S l).o = orientation k (S j).o)
    (rs : (S j).r = (a.sourceChart.radius : ℝ))
    (rt : (S l).r = (a.targetChart.radius : ℝ))
    (sc : realCenter a.sourceChart = B.map (fun q => (q : ℝ)) *ᵥ (S j).theta0)
    (sf : realFrame a.sourceChart = B.map (fun q => (q : ℝ)) * (S j).Mth)
    (tc : realCenter a.targetChart = (S l).theta0)
    (tf : realFrame a.targetChart = (S l).Mth)
    (w : Fin 4 → ℝ) (sphere : wnorm w = (S j).r) (hit : c.Hits (S j).r w) :
    Mixed.EdgeX.SeedTargetEHolds S A E j (.seed (.t1 l k (blockPerm rf rb) (blockPerm cf cb))) w := by
  obtain ⟨u, hu, wound⟩ := physical_interior valid named (sphere.trans rs) (rs ▸ hit)
  have coord : realCenter a.targetChart + realFrame a.targetChart *ᵥ u =
      (realCenter a.sourceChart + realFrame a.sourceChart *ᵥ w) +
        (2 * Real.pi) • (fun i => (a.winding i : ℝ)) := by
    funext i
    exact wound i
  rw [tc, tf, sc, sf] at coord
  apply seedTarget_of_chart S A E j l k rf rb cf cb w sphere.le ho (u := u) (rt.symm ▸ hu) a.winding
  simpa only [angles_eq_mulVec k rf cf B entries, Mixed.SeedBallCert.θ,
    Matrix.mulVec_add, Matrix.mulVec_mulVec] using coord

run_cmd do
  for ax in ← Lean.collectAxioms ``cap_transfer do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.LeadingT1
