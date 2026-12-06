import MUB6Joint.Mixed.RoundedLeadingT1Seed3
import MUB6Joint.Mixed.LeadingT1Cap
import MUB6Joint.Mixed.PhysicalT0Semantic
import MUB6Joint.Mixed.RecordFree
import MUB6Joint.Mixed.SelectedTargets.SeedBatch0000
import MUB6Joint.Seed3CapHcover
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
noncomputable section
namespace MUB6Joint.Seed3LeadingT1
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open MUB6Joint.MixedFourier.AffineCaps (ChartMatches NamesCap)
open MUB6Joint.MixedFourier.AffineCaps.LeadingT1 (TransferGroup Row)
open MUB6Joint.MixedFourier.AffineCaps.LeadingT1.Seed3
open MUB6Joint.LeadingT1
open MUB6Joint.Seed3CapHcover (publishedCaps)

def source : Mixed.Selected.Id := ⟨3, by decide +kernel⟩
def dst (n : Fin 1) : Mixed.Selected.Id :=
  ⟨(![688] : Fin 1 → Fin 2775) n, by fin_cases n; decide +kernel⟩
def cap : Fin 1 → Fin 32 := ![18]
def row : Fin 1 → Row :=
  ![row3_18]
def reverse3 : Equiv.Perm I3 :=
  ⟨![2,1,0], ![2,1,0], by decide +kernel, by decide +kernel⟩
private abbrev stay : Equiv.Perm I3 := Equiv.refl _
def B : Matrix (Fin 4) (Fin 4) ℚ := !![1,-1,-1,1; 0,-1,0,1; 0,0,-1,1; 0,0,0,1]

theorem locators : ∀ n : Fin 1,
    (row n).geometry.seed = source.val.val ∧ (row n).capIndex = (cap n).val ∧
    (row n).geometry.group = 6 ∧
    (row n).geometry.target = (dst n).val.val ∧
    Mixed.Selected.tags0003[(cap n).val]'(by
      have h := (cap n).isLt
      change (cap n).val < 32
      exact h) = ⟨(row n).geometry.group, .T1, (dst n).val.val⟩ ∧
    (row n).geometry.op = .id ∧ (∀ i, (row n).geometry.rows i = reverse3 i) ∧
    (∀ i, (row n).geometry.cols i = reverse3 i) ∧
    (row n).geometry.winding = ![-1,-1,-1,0] ∧ (row n).physicalCap = publishedCaps (cap n) := by
  decide +kernel

private theorem valid (n : Fin 1) :
    (row n).charted.Valid ∧ NamesCap (row n).charted (publishedCaps (cap n)) := by
  have hcap : (row n).physicalCap = publishedCaps (cap n) := (locators n).2.2.2.2.2.2.2.2.2
  rw [← hcap]
  fin_cases n
  · exact row3_18_valid

private theorem entries (i n : Fin 4) :
    (B i n : ℝ) = angles 0 reverse3 reverse3 (Pi.single n 1) i := by
  have read (θ : Fin 4 → ℝ) : angles 0 reverse3 reverse3 θ =
      ![θ 0 - θ 1 - θ 2 + θ 3, 0 - θ 1 - 0 + θ 3,
        0 - 0 - θ 2 + θ 3, 0 - 0 - 0 + θ 3] := by
    funext j
    fin_cases j <;> rfl
  rw [read]
  fin_cases i <;> fin_cases n <;> norm_num [B, Pi.single_apply]

private theorem coefficients : ∀ (n : Fin 1) (i j : Fin 4),
    ((row n).geometry.cornerMap i j : ℚ) = B i j := by
  intro n i j
  fin_cases n; fin_cases i <;> fin_cases j <;> decide +kernel

theorem transfer (S : Mixed.Selected.Id → Mixed.SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert) (n : Fin 1)
    (hs : ChartMatches (S source) (row n).geometry.originalChart)
    (ht : ChartMatches (S (dst n)) (row n).geometry.targetChart)
    {w : Fin 4 → ℝ} (sphere : wnorm w = (S source).r) (hit : (publishedCaps (cap n)).Hits (S source).r w) :
    Mixed.EdgeX.SeedTargetEHolds S Mixed.noRecords E source
      (.seed (.t1 (dst n) 0 (blockPerm reverse3 stay) (blockPerm reverse3 stay))) w := by
  let g := (row n).geometry
  have center : realCenter g.sourceChart = B.map (fun q => (q : ℝ)) *ᵥ (S source).theta0 := by
    funext i
    change ((∑ j : Fin 4, (g.cornerMap i j : ℚ) * g.originalChart.center j : ℚ) : ℝ) =
      ∑ j : Fin 4, (B i j : ℝ) * (S source).theta0 j
    simp only [g, coefficients, Rat.cast_sum, Rat.cast_mul, hs.center]
  have frame : realFrame g.sourceChart = B.map (fun q => (q : ℝ)) * (S source).Mth := by
    apply Matrix.ext
    intro i j
    change ((∑ a : Fin 4, (g.cornerMap i a : ℚ) * g.originalChart.frame a j : ℚ) : ℝ) =
      ∑ a : Fin 4, (B i a : ℝ) * (S source).Mth a j
    simp only [g, coefficients, Rat.cast_sum, Rat.cast_mul, hs.frame]
  have orient : (S (dst n)).o = orientation 0 (S source).o := by
    change (S (dst n)).o = (S source).o
    apply Units.ext
    exact ht.orientation.trans ((show g.targetChart.orientation = g.originalChart.orientation by
      fin_cases n; rfl).trans hs.orientation.symm)
  exact cap_transfer S Mixed.noRecords E source (dst n) 0 reverse3 stay reverse3 stay B
    entries (row n).charted (publishedCaps (cap n)) (valid n).1 (valid n).2
    orient hs.radius ht.radius center frame (funext fun i => (ht.center i).symm)
    (Matrix.ext fun i j => (ht.frame i j).symm) w sphere hit

run_cmd do
  for decl in [``locators, ``transfer] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.Seed3LeadingT1
