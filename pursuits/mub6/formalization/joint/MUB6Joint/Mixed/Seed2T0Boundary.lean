import MUB6Joint.Mixed.RoundedT0Seed2
import MUB6Joint.Mixed.PhysicalT0Semantic
import MUB6Joint.Mixed.SelectedTargets.SeedBatch0000
import MUB6Joint.Seed2ShellHcover
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000

noncomputable section
namespace MUB6Joint.Seed2T0Boundary
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer (ChartedEntry RationalChart)
open QatlibOpenQuestions.MUB6.SeedAtlas (Cap)
open QatlibOpenQuestions.MUB6.SeedAtlas.SourceData
open MUB6Joint.MixedFourier.AffineCaps (BoundT0 ChartMatches NamesCap)
open MUB6Joint.MixedFourier.AffineCaps.CompactT0.RoundedShard2to3
open MUB6Joint.Seed2CapHcover (publishedCaps shell_hcover)
open MUB6Joint.Seed2BallShell (P U t lamF ball)

/-- Definitionally the empty record family used by the record-free global consumer. -/
abbrev emptyRecords : Empty → RecordCert := Empty.elim

abbrev Id := Mixed.Selected.Id
abbrev Method := Mixed.LocalMethod P U (Seed2.radius : ℝ) (Seed2.budget : ℝ) t lamF
def source : Id := ⟨2, by decide +kernel⟩

/-- Install the actual original C1-checked shell at 2. Other selected seed balls are inputs. -/
def install (method : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert)
    (j : Id) : Mixed.SeedBallCert :=
  if h : j = source then ball method else other j h

theorem at_source (method : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert) :
    install method other source = ball method := by simp [install]

/-- Nine positions in the original 24-cap row, in increasing original cap order. -/
def capIndex : Fin 9 → Fin 24 := ![1, 2, 4, 5, 6, 8, 15, 16, 17]
def groupIndex : Fin 9 → Nat := ![9, 14, 10, 4, 0, 16, 36, 39, 30]
def dst : Fin 9 → Id :=
  ![⟨2428, by decide +kernel⟩, ⟨795, by decide +kernel⟩, ⟨501, by decide +kernel⟩,
    ⟨0, by decide +kernel⟩, ⟨228, by decide +kernel⟩, ⟨290, by decide +kernel⟩,
    ⟨3, by decide +kernel⟩, ⟨445, by decide +kernel⟩, ⟨457, by decide +kernel⟩]
def targetChart : Fin 9 → RationalChart :=
  ![chart2428, chart795, chart501, chart0, chart228, chart290, chart3, chart445, chart457]
abbrev entry (k : Fin 9) : ChartedEntry := (rows k).row.charted
abbrev physicalCap (k : Fin 9) : Cap := publishedCaps (capIndex k)

/-- Bind seed, original cap, original group, original target, four turns, cap literal, and tag. -/
theorem original_entries : ∀ k : Fin 9,
    (entry k).seed = source.val.val ∧ (entry k).cap = (capIndex k).val ∧
    (entry k).group = groupIndex k ∧ (entry k).target = (dst k).val.val ∧
    (∀ i : Fin 4, (entry k).winding i = 0) ∧ (rows k).row.physicalCap = physicalCap k ∧
    Mixed.Selected.tags0002.get (Fin.cast (show 24 = Mixed.Selected.tags0002.length by decide +kernel) (capIndex k)) =
      ⟨groupIndex k, .T0, (dst k).val.val⟩ := by decide +kernel

theorem source_chart_at (k : Fin 9) : (entry k).sourceChart = chart2 := by fin_cases k <;> rfl
theorem target_chart_at (k : Fin 9) : (entry k).targetChart = targetChart k := by fin_cases k <;> rfl

/-- The shell's exact stored fields coincide with the numeric source chart of the Gram proofs. -/
theorem shell_matches (method : Method) : ChartMatches (ball method) chart2 := by
  refine ⟨fun i => ?_, fun i j => ?_, ?_, ?_⟩
  · have e : Seed2.theta i = chart2.center i := by
      fin_cases i <;> decide +kernel
    exact congrArg (fun q : ℚ => (q : ℝ)) e
  · have e : Seed2.frame i j = chart2.frame i j := by
      fin_cases i <;> fin_cases j <;> decide +kernel
    exact congrArg (fun q : ℚ => (q : ℝ)) e
  · have e : Seed2.radius = chart2.radius := by decide +kernel
    exact congrArg (fun q : ℚ => (q : ℝ)) e
  · change (1 : ℤ) = chart2.orientation
    decide +kernel

/-- Compact certified row at each source slot, with its actual target ball and chart match. -/
def bound (method : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert)
    (k : Fin 9) (target : ChartMatches (install method other (dst k)) (targetChart k)) :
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

/-- Every true boundary hit in one of the nine actual T0 caps satisfies its original transfer. -/
theorem transfers (method : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (k : Fin 9) (target : ChartMatches (install method other (dst k)) (targetChart k))
    (w : Fin 4 → ℝ) (hw : wnorm w = (install method other source).r)
    (hit : (physicalCap k).Hits (install method other source).r w) :
    SeedTargetEHolds (install method other) emptyRecords E source
      (.seed (.t0 (dst k) (entry k).winding)) w :=
  (bound method other k target).transfer emptyRecords E w hw hit

/-- The 15 complementary original cap slots remain to be supplied by the T1 line. -/
def t1Index : Fin 15 → Fin 24 := ![0, 3, 7, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23]

def route : Fin 24 → Sum (Fin 9) (Fin 15) :=
  ![.inr 0, .inl 0, .inl 1, .inr 1, .inl 2, .inl 3, .inl 4, .inr 2,
    .inl 5, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6,
    .inl 7, .inl 8, .inr 9, .inr 10, .inr 11, .inr 12, .inr 13, .inr 14]

theorem route_index : ∀ i : Fin 24, Sum.elim capIndex t1Index (route i) = i := by decide +kernel

/-- Preserve the original T1 target actions while leaving their physical proofs explicit. -/
structure T1Slot where
  group : Nat
  dest : Id
  op : Fin 4
  rows : Equiv.Perm I6
  cols : Equiv.Perm I6
  winding : Fin 4 → ℤ

private def mk6 (p q : Fin 6 → Fin 6) (hp : ∀ x, q (p x) = x) (hq : ∀ x, p (q x) = x) :
    Equiv.Perm I6 :=
  let six : I6 ≃ Fin 6 := finSumFinEquiv
  six.trans ((⟨p,q,hp,hq⟩ : Equiv.Perm (Fin 6)).trans six.symm)
private def p210345 : Equiv.Perm I6 :=
  mk6 ![2, 1, 0, 3, 4, 5] ![2, 1, 0, 3, 4, 5] (by decide +kernel) (by decide +kernel)
private def p354012 : Equiv.Perm I6 :=
  mk6 ![3, 5, 4, 0, 1, 2] ![3, 4, 5, 0, 2, 1] (by decide +kernel) (by decide +kernel)
private def p435012 : Equiv.Perm I6 :=
  mk6 ![4, 3, 5, 0, 1, 2] ![3, 4, 5, 1, 0, 2] (by decide +kernel) (by decide +kernel)
private def p453012 : Equiv.Perm I6 :=
  mk6 ![4, 5, 3, 0, 1, 2] ![3, 4, 5, 2, 0, 1] (by decide +kernel) (by decide +kernel)
private def p534012 : Equiv.Perm I6 :=
  mk6 ![5, 3, 4, 0, 1, 2] ![3, 4, 5, 1, 2, 0] (by decide +kernel) (by decide +kernel)

def t1 : Fin 15 → T1Slot := ![
    ⟨3, ⟨5, by decide +kernel⟩, 0, p210345, p210345, ![-1, -1, -1, 0]⟩,
    ⟨1, ⟨591, by decide +kernel⟩, 0, p210345, p210345, ![-1, -1, -1, 0]⟩,
    ⟨22, ⟨795, by decide +kernel⟩, 0, p210345, p210345, ![-1, -1, -1, 0]⟩,
    ⟨5, ⟨396, by decide +kernel⟩, 0, p210345, p210345, ![-1, -1, -1, 0]⟩,
    ⟨11, ⟨391, by decide +kernel⟩, 0, p210345, p210345, ![-1, -1, -1, 0]⟩,
    ⟨27, ⟨5, by decide +kernel⟩, 1, p435012, p453012, ![0, -1, -1, 0]⟩,
    ⟨6, ⟨461, by decide +kernel⟩, 0, p210345, p210345, ![-1, -1, -1, 0]⟩,
    ⟨8, ⟨6, by decide +kernel⟩, 0, p210345, p210345, ![-1, -1, -1, 0]⟩,
    ⟨15, ⟨1, by decide +kernel⟩, 0, p210345, p210345, ![-1, -1, -1, 0]⟩,
    ⟨32, ⟨501, by decide +kernel⟩, 1, p534012, p354012, ![1, 0, 0, 0]⟩,
    ⟨25, ⟨0, by decide +kernel⟩, 1, p534012, p354012, ![1, 0, 0, 0]⟩,
    ⟨23, ⟨2, by decide +kernel⟩, 0, p210345, p210345, ![-1, -1, -1, 0]⟩,
    ⟨35, ⟨3, by decide +kernel⟩, 1, p534012, p354012, ![1, 0, 0, 0]⟩,
    ⟨19, ⟨688, by decide +kernel⟩, 0, p210345, p210345, ![-1, -1, -1, 0]⟩,
    ⟨29, ⟨461, by decide +kernel⟩, 1, p435012, p453012, ![0, -1, -1, 0]⟩]

theorem t1_locators : ∀ a : Fin 15,
    Mixed.Selected.tags0002.get (Fin.cast (show 24 = Mixed.Selected.tags0002.length by decide +kernel) (t1Index a)) =
      ⟨(t1 a).group, .T1, (t1 a).dest.val.val⟩ := by decide +kernel

def nextTarget : Fin 24 → SeedTargetE Id Empty (Fin 1) := fun i =>
  Sum.elim (fun k => .seed (.t0 (dst k) (entry k).winding))
    (fun a => .seed (.t1 (t1 a).dest (t1 a).op (t1 a).rows (t1 a).cols)) (route i)

/-- The source shell and its polar theorem install all 24 actual cap slots. This
consumer supplies 9 T0 transfers and requests all 15 remaining physical T1 transfers. -/
def cover_of_remaining_t1 (method : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (targets : ∀ k : Fin 9, ChartMatches (install method other (dst k)) (targetChart k))
    (rest : ∀ (a : Fin 15) (w : Fin 4 → ℝ), (publishedCaps (t1Index a)).Hits (install method other source).r w →
      wnorm w = (install method other source).r →
      SeedTargetEHolds (install method other) emptyRecords E source
        (.seed (.t1 (t1 a).dest (t1 a).op (t1 a).rows (t1 a).cols)) w) :
    SeedBoundaryCoverE (install method other) emptyRecords E source where
  β := Fin 24
  box i := {w | (publishedCaps i).Hits (install method other source).r w}
  tgt := nextTarget
  hcover := by
    rw [at_source]
    exact shell_hcover method
  htransfer := by
    intro i w hit sphere
    change (publishedCaps i).Hits (install method other source).r w at hit
    cases slot : route i with
    | inl k =>
      have own : capIndex k = i := by simpa only [slot, Sum.elim_inl] using route_index i
      have mapped := transfers method other E k (targets k) w sphere
        (by simpa only [physicalCap, own] using hit)
      simpa only [nextTarget, slot, Sum.elim_inl] using mapped
    | inr a =>
      have own : t1Index a = i := by simpa only [slot, Sum.elim_inr] using route_index i
      have mapped := rest a w (by simpa only [own] using hit) sphere
      simpa only [nextTarget, slot, Sum.elim_inr] using mapped

run_cmd do
  for decl in [``shell_matches, ``original_entries, ``bound, ``transfers, ``t1_locators,
      ``route_index, ``cover_of_remaining_t1] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.Seed2T0Boundary
