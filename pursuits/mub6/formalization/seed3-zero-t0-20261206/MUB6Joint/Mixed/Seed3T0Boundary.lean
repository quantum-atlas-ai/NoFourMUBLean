import MUB6Joint.Mixed.RoundedT0Seed3
import MUB6Joint.Mixed.PhysicalT0Semantic
import MUB6Joint.Mixed.SelectedTargets.SeedBatch0000
import MUB6Joint.Seed3ShellHcover
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace MUB6Joint.Seed3T0Boundary
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer (ChartedEntry RationalChart)
open QatlibOpenQuestions.MUB6.SeedAtlas (Cap)
open QatlibOpenQuestions.MUB6.SeedAtlas.SourceData
open MUB6Joint.MixedFourier.AffineCaps (BoundT0 ChartMatches NamesCap)
open MUB6Joint.MixedFourier.AffineCaps.CompactT0.RoundedShard3to4
open MUB6Joint.Seed3CapHcover (publishedCaps)
open MUB6Joint.Seed3BallShell (P U t lamF ball)

abbrev Id := Mixed.Selected.Id
abbrev Method := Mixed.LocalMethod P U (Seed3.radius : ℝ) (Seed3.budget : ℝ) t lamF
def source : Id := ⟨3, by decide +kernel⟩

def install (method : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert)
    (j : Id) : Mixed.SeedBallCert :=
  if h : j = source then ball method else other j h

theorem at_source (method : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert) :
    install method other source = ball method := by simp [install]

def capIndex : Fin 14 → Fin 32 := ![0, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 16, 17, 21]
def groupIndex : Fin 14 → Nat := ![9, 3, 11, 14, 2, 0, 4, 34, 20, 17, 8, 47, 30, 27]
def dst : Fin 14 → Id := ![⟨643, by decide +kernel⟩, ⟨908, by decide +kernel⟩, ⟨485, by decide +kernel⟩, ⟨0, by decide +kernel⟩, ⟨795, by decide +kernel⟩, ⟨172, by decide +kernel⟩, ⟨126, by decide +kernel⟩, ⟨4, by decide +kernel⟩, ⟨330, by decide +kernel⟩, ⟨878, by decide +kernel⟩, ⟨249, by decide +kernel⟩, ⟨368, by decide +kernel⟩, ⟨501, by decide +kernel⟩, ⟨596, by decide +kernel⟩]
def targetChart : Fin 14 → RationalChart := ![chart643, chart908, chart485, chart0, chart795, chart172, chart126, chart4, chart330, chart878, chart249, chart368, chart501, chart596]
abbrev entry (k : Fin 14) : ChartedEntry := (rows k).row.charted
abbrev physicalCap (k : Fin 14) : Cap := publishedCaps (capIndex k)

theorem original_entries : ∀ k : Fin 14,
    (entry k).seed = source.val.val ∧ (entry k).cap = (capIndex k).val ∧
    (entry k).group = groupIndex k ∧ (entry k).target = (dst k).val.val ∧
    (∀ i : Fin 4, (entry k).winding i = 0) ∧ (rows k).row.physicalCap = physicalCap k ∧
    Mixed.Selected.tags0003.get (Fin.cast (show 32 = Mixed.Selected.tags0003.length by decide +kernel) (capIndex k)) =
      ⟨groupIndex k, .T0, (dst k).val.val⟩ := by decide +kernel

theorem source_chart_at (k : Fin 14) : (entry k).sourceChart = chart3 := by fin_cases k <;> rfl
theorem target_chart_at (k : Fin 14) : (entry k).targetChart = targetChart k := by fin_cases k <;> rfl

theorem shell_matches (method : Method) : ChartMatches (ball method) chart3 := by
  refine ⟨fun i => ?_, fun i j => ?_, ?_, ?_⟩
  · have e : Seed3.theta i = chart3.center i := by fin_cases i <;> decide +kernel
    exact congrArg (fun q : ℚ => (q : ℝ)) e
  · have e : Seed3.frame i j = chart3.frame i j := by fin_cases i <;> fin_cases j <;> decide +kernel
    exact congrArg (fun q : ℚ => (q : ℝ)) e
  · have e : Seed3.radius = chart3.radius := by decide +kernel
    exact congrArg (fun q : ℚ => (q : ℝ)) e
  · change (1 : ℤ) = chart3.orientation
    decide +kernel

def bound (method : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert)
    (k : Fin 14) (target : ChartMatches (install method other (dst k)) (targetChart k)) :
    BoundT0 (install method other) (fun j : Id => j.val.val) source (capIndex k).val
      (groupIndex k) (physicalCap k) where
  target := dst k
  entry := entry k
  valid := (all_valid k).1
  named := by
    obtain ⟨_, _, _, _, _, hc, _⟩ := original_entries k
    rw [← hc]
    exact (all_valid k).2
  source_id := (original_entries k).1
  cap_id := (original_entries k).2.1
  group_id := (original_entries k).2.2.1
  target_id := (original_entries k).2.2.2.1
  source_chart := by
    rw [source_chart_at, at_source]
    exact shell_matches method
  target_chart := by
    rw [target_chart_at]
    exact target

theorem transfers (method : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (k : Fin 14) (target : ChartMatches (install method other (dst k)) (targetChart k))
    (w : Fin 4 → ℝ) (hw : wnorm w = (install method other source).r)
    (hit : (physicalCap k).Hits (install method other source).r w) :
    SeedTargetEHolds (install method other) (Empty.elim : Empty → RecordCert) E source
      (.seed (.t0 (dst k) (entry k).winding)) w :=
  (bound method other k target).transfer Empty.elim E w hw hit

#print axioms transfers
run_cmd do
  for decl in [``original_entries, ``shell_matches, ``bound, ``transfers] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end MUB6Joint.Seed3T0Boundary
