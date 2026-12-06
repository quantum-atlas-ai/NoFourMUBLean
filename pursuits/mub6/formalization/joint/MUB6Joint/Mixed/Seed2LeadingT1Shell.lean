import MUB6Joint.Mixed.Seed2LeadingT1
import MUB6Joint.Seed2BallShell

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace MUB6Joint.Seed2LeadingT1
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open MUB6Joint.MixedFourier.AffineCaps (ChartMatches)
open MUB6Joint.MixedFourier.AffineCaps.LeadingT1.Seed2 (chart2)
open MUB6Joint.Seed2BallShell (P U t lamF ball)
open QatlibOpenQuestions.MUB6.SeedAtlas.SourceData
open MUB6Joint.Seed2CapHcover (publishedCaps)
open MUB6Joint.LeadingT1 (blockPerm)

abbrev Method := Mixed.LocalMethod P U (Seed2.radius : ℝ) (Seed2.budget : ℝ) t lamF

private theorem original_chart (n : Fin 10) : (row n).geometry.originalChart = chart2 := by
  fin_cases n <;> rfl

/-- Every physical parameter of the actual Seed 2 shell agrees with the source chart. -/
theorem shell_matches (method : Method) : ChartMatches (ball method) chart2 := by
  have hc : ∀ i, Seed2.theta i = chart2.center i := by
    intro i; fin_cases i <;> decide +kernel
  have hf : ∀ i j, Seed2.frame i j = chart2.frame i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hr : Seed2.radius = chart2.radius := by decide +kernel
  exact ⟨fun i => congrArg (fun x : ℚ => (x : ℝ)) (hc i),
    fun i j => congrArg (fun x : ℚ => (x : ℝ)) (hf i j),
    congrArg (fun x : ℚ => (x : ℝ)) hr, rfl⟩

theorem transfer_shell (S : Mixed.Selected.Id → Mixed.SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert) (method : Method)
    (hs : S source = ball method) (n : Fin 10) (ht : ChartMatches (S (dst n)) (row n).geometry.targetChart)
    {w : Fin 4 → ℝ} (sphere : wnorm w = (S source).r) (hit : (publishedCaps (cap n)).Hits (S source).r w) :
    Mixed.EdgeX.SeedTargetEHolds S Mixed.noRecords E source
      (.seed (.t1 (dst n) 0 (blockPerm reverse3 (Equiv.refl _)) (blockPerm reverse3 (Equiv.refl _)))) w := by
  exact transfer S E n (by rw [hs,original_chart]; exact shell_matches method) ht sphere hit

/-- Source slot 20 goes back to the very same installed seed. Both chart matches are discharged. -/
theorem self20 (S : Mixed.Selected.Id → Mixed.SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert) (method : Method) (hs : S source = ball method)
    {w : Fin 4 → ℝ} (sphere : wnorm w = (S source).r) (hit : (publishedCaps 20).Hits (S source).r w) :
    Mixed.EdgeX.SeedTargetEHolds S Mixed.noRecords E source
      (.seed (.t1 source 0 (blockPerm reverse3 (Equiv.refl _)) (blockPerm reverse3 (Equiv.refl _)))) w := by
  have bind : ChartMatches (S (dst 8)) (row 8).geometry.targetChart := by
    change ChartMatches (S source) chart2
    rw [hs]
    exact shell_matches method
  exact transfer_shell S E method hs 8 bind sphere hit

run_cmd do
  for decl in [``shell_matches, ``transfer_shell, ``self20] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.Seed2LeadingT1
