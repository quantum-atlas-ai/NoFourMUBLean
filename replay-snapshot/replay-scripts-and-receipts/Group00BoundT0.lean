import MUB6Joint.Mixed.Group00Coverage
import MUB6Joint.Mixed.PhysicalAffineCap
import QatlibOpenQuestions.OpenQuestions.MUB6.PilotT0Seed2346
import QatlibOpenQuestions.OpenQuestions.MUB6.PilotT0Seed2598
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2346.Tables
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2598.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.Pilot
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer

/-- Coordinate equality between a rational transfer endpoint and an installed atlas row. -/
private def Agrees (a : RationalChart) (b : SourceRow) : Prop :=
  a.radius = b.entry.2.val.radius ∧
    (∀ i, a.center i = b.theta i) ∧ (∀ i j, a.frame i j = b.frame i j)

private theorem installed_radius (b : SourceRow) (x : XExclusion (7/40)) (c1 : b.Matched) :
    (b.install x c1).r = (b.entry.2.val.radius : ℝ) := rfl

private theorem installed_phase (a : RationalChart) (b : SourceRow) (h : Agrees a b)
    (x : XExclusion (7/40)) (c1 : b.Matched) (u : Fin 4 → ℝ) (i : Fin 4) :
    (b.install x c1).θ u i = (a.center i : ℝ) + ∑ j, (a.frame i j : ℝ) * u j := by
  change (b.theta i : ℝ) + (∑ j, (b.frame i j : ℝ) * u j) = _
  simp only [h.2.1, h.2.2]

private theorem install_transfer (x : XExclusion (7/40)) (c1 : ∀ i, MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (s d : Fin 4) (a : ChartedEntry) (c : QatlibOpenQuestions.MUB6.SeedAtlas.Cap)
    (valid : a.Valid) (named : AffineCaps.NamesCap a c)
    (src : Agrees a.sourceChart (chart s)) (dst : Agrees a.targetChart (chart d))
    (oriented : (chart d).orient = (chart s).orient) {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows x c1 other (ids s)).r)
    (hit : c.Hits (rows x c1 other (ids s)).r w) :
    SeedTargetEHolds (rows x c1 other) Mixed.noRecords E (ids s) (.seed (.t0 (ids d) a.winding)) w := by
  have sourceRadius : (rows x c1 other (ids s)).r = (a.sourceChart.radius : ℝ) := by
    rw [rows_at_fourier]
    exact (installed_radius _ x (c1 s)).trans (congrArg (fun q : ℚ => (q : ℝ)) src.1.symm)
  have targetRadius : (rows x c1 other (ids d)).r = (a.targetChart.radius : ℝ) := by
    rw [rows_at_fourier]
    exact (installed_radius _ x (c1 d)).trans (congrArg (fun q : ℚ => (q : ℝ)) dst.1.symm)
  rw [sourceRadius] at hit
  obtain ⟨u, interior, phase⟩ := AffineCaps.physical_interior valid named
    (sphere.trans sourceRadius) hit
  simp only [SeedTargetEHolds]
  refine ⟨?_, u, ?_, ?_⟩
  · rw [rows_at_fourier, rows_at_fourier]
    exact oriented
  · rw [targetRadius]
    exact interior
  · funext i
    simp only [rows_at_fourier, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change ((chart d).install x (c1 d)).θ u i =
      ((chart s).install x (c1 s)).θ w i + 2 * Real.pi * (a.winding i : ℝ)
    rw [installed_phase _ _ dst, installed_phase _ _ src]
    exact phase i

/-- Original cap 11 of seed 2346 lands strictly inside the installed seed 2598. -/
theorem cap2346to2598 (x : XExclusion (7/40)) (c1 : ∀ i, MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert) {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows x c1 other (ids 0)).r)
    (hit : (Generated.Seed2346.caps 11).Hits (rows x c1 other (ids 0)).r w) :
    SeedTargetEHolds (rows x c1 other) Mixed.noRecords E (ids 0)
      (.seed (.t0 (ids 2) Shard2346to2347.row2346cap11.winding)) w :=
  install_transfer x c1 other E 0 2 _ _ Shard2346to2347.row2346cap11_valid
    (by unfold AffineCaps.NamesCap; decide +kernel)
    (by
      refine ⟨?_, ?_, ?_⟩
      · decide +kernel
      · intro i
        fin_cases i <;> decide +kernel
      · intro i j
        fin_cases i <;> fin_cases j <;> decide +kernel)
    (by
      refine ⟨?_, ?_, ?_⟩
      · decide +kernel
      · intro i
        fin_cases i <;> decide +kernel
      · intro i j
        fin_cases i <;> fin_cases j <;> decide +kernel) rfl sphere hit

/-- Original cap 4 of seed 2598 lands strictly inside the installed seed 2346. -/
theorem cap2598to2346 (x : XExclusion (7/40)) (c1 : ∀ i, MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert) {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows x c1 other (ids 2)).r)
    (hit : (Generated.Seed2598.caps 4).Hits (rows x c1 other (ids 2)).r w) :
    SeedTargetEHolds (rows x c1 other) Mixed.noRecords E (ids 2)
      (.seed (.t0 (ids 0) Shard2598to2599.row2598cap4.winding)) w :=
  install_transfer x c1 other E 2 0 _ _ Shard2598to2599.row2598cap4_valid
    (by unfold AffineCaps.NamesCap; decide +kernel)
    (by
      refine ⟨?_, ?_, ?_⟩
      · decide +kernel
      · intro i
        fin_cases i <;> decide +kernel
      · intro i j
        fin_cases i <;> fin_cases j <;> decide +kernel)
    (by
      refine ⟨?_, ?_, ?_⟩
      · decide +kernel
      · intro i
        fin_cases i <;> decide +kernel
      · intro i j
        fin_cases i <;> fin_cases j <;> decide +kernel) rfl sphere hit

#print axioms cap2346to2598
#print axioms cap2598to2346
run_cmd do
  for decl in #[``cap2346to2598, ``cap2598to2346] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Pilot
