import MUB6Joint.Mixed.Seed2T0Boundary
import MUB6Joint.Mixed.Seed2LeadingT1Shell

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section

namespace MUB6Joint.Seed2C2Assembly
open Hadamard6 Matrix NoFourMUBs NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open MUB6Joint.Seed2T0Boundary (Id Method source install)
open MUB6Joint.MixedFourier.AffineCaps (ChartMatches)
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer (RationalChart)
open MUB6Joint.Seed2CapHcover (publishedCaps)
open MUB6Joint.LeadingT1 (blockPerm)

/-- Nine T0 targets, then eight external leading-T1 targets not yet listed.
Leading cap 7 uses the same actual seed 795 as T0 cap 2. Leading cap 20 returns to 2. -/
def externalId : Fin 17 → Id :=
  ![Seed2T0Boundary.dst 0, Seed2T0Boundary.dst 1, Seed2T0Boundary.dst 2, Seed2T0Boundary.dst 3,
    Seed2T0Boundary.dst 4, Seed2T0Boundary.dst 5, Seed2T0Boundary.dst 6, Seed2T0Boundary.dst 7,
    Seed2T0Boundary.dst 8, Seed2LeadingT1.dst 0, Seed2LeadingT1.dst 1, Seed2LeadingT1.dst 3,
    Seed2LeadingT1.dst 4, Seed2LeadingT1.dst 5, Seed2LeadingT1.dst 6, Seed2LeadingT1.dst 7,
    Seed2LeadingT1.dst 9]

def externalChart : Fin 17 → RationalChart :=
  ![Seed2T0Boundary.targetChart 0, Seed2T0Boundary.targetChart 1, Seed2T0Boundary.targetChart 2,
    Seed2T0Boundary.targetChart 3, Seed2T0Boundary.targetChart 4, Seed2T0Boundary.targetChart 5,
    Seed2T0Boundary.targetChart 6, Seed2T0Boundary.targetChart 7, Seed2T0Boundary.targetChart 8,
    (Seed2LeadingT1.row 0).geometry.targetChart, (Seed2LeadingT1.row 1).geometry.targetChart,
    (Seed2LeadingT1.row 3).geometry.targetChart, (Seed2LeadingT1.row 4).geometry.targetChart,
    (Seed2LeadingT1.row 5).geometry.targetChart, (Seed2LeadingT1.row 6).geometry.targetChart,
    (Seed2LeadingT1.row 7).geometry.targetChart, (Seed2LeadingT1.row 9).geometry.targetChart]

def ExternalMatches (S : Id → Mixed.SeedBallCert) : Prop :=
  ∀ t : Fin 17, ChartMatches (S (externalId t)) (externalChart t)

theorem external_distinct :
    (∀ a b : Fin 17, externalId a = externalId b → a = b) ∧
    ∀ a : Fin 17, externalId a ≠ source := by decide +kernel

private theorem t0_matches {S : Id → Mixed.SeedBallCert} (h : ExternalMatches S) (k : Fin 9) :
    ChartMatches (S (Seed2T0Boundary.dst k)) (Seed2T0Boundary.targetChart k) := by
  fin_cases k
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact h 6
  · exact h 7
  · exact h 8

private theorem leading_matches (m : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert)
    (h : ExternalMatches (install m other)) (k : Fin 10) :
    ChartMatches (install m other (Seed2LeadingT1.dst k)) (Seed2LeadingT1.row k).geometry.targetChart := by
  fin_cases k
  · exact h 9
  · exact h 10
  · exact h 1
  · exact h 11
  · exact h 12
  · exact h 13
  · exact h 14
  · exact h 15
  · change ChartMatches (install m other source)
      MUB6Joint.MixedFourier.AffineCaps.LeadingT1.Seed2.chart2
    rw [Seed2T0Boundary.at_source]
    exact Seed2LeadingT1.shell_matches m
  · exact h 16

/-- The original 15-entry T1 table interleaves ten leading and five opposite-corner slots. -/
def leadingSlot : Fin 10 → Fin 15 := ![0,1,2,3,4,6,7,8,11,13]
def oppositeSlot : Fin 5 → Fin 15 := ![5,9,10,12,14]
def classify : Fin 15 → Fin 10 ⊕ Fin 5 :=
  ![.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inr 0,.inl 5,.inl 6,.inl 7,.inr 1,
    .inr 2,.inl 8,.inr 3,.inl 9,.inr 4]

theorem classify_at : ∀ a : Fin 15,
    Sum.elim leadingSlot oppositeSlot (classify a) = a := by decide +kernel

private abbrev leadingPerm : Equiv.Perm I6 :=
  blockPerm Seed2LeadingT1.reverse3 (Equiv.refl _)

/-- The leading producer's action is compared on all six row and column indices.
The compact T1 slot and original cap slot are independently compared. -/
theorem leading_bindings : ∀ k : Fin 10,
    let a := leadingSlot k
    Seed2T0Boundary.t1Index a = Seed2LeadingT1.cap k ∧
    (Seed2T0Boundary.t1 a).dest = Seed2LeadingT1.dst k ∧
    (Seed2T0Boundary.t1 a).group = (Seed2LeadingT1.row k).geometry.group ∧
    (Seed2T0Boundary.t1 a).op = 0 ∧
    (∀ i : I6, (Seed2T0Boundary.t1 a).rows i = leadingPerm i) ∧
    (∀ i : I6, (Seed2T0Boundary.t1 a).cols i = leadingPerm i) ∧
    (∀ i : Fin 4, (Seed2T0Boundary.t1 a).winding i = (Seed2LeadingT1.row k).geometry.winding i) := by
  decide +kernel

def oppositeCap : Fin 5 → Fin 24 := ![11,18,19,21,23]

/-- The five remaining physical obligations retain their published group, target, conjugation
and winding. Row/column permutations in the transfer predicate come from the same original slot. -/
theorem opposite_bindings : ∀ i : Fin 5,
    let a := oppositeSlot i
    Seed2T0Boundary.t1Index a = oppositeCap i ∧
    (Seed2T0Boundary.t1 a).group = (![27,32,25,35,29] : Fin 5 → Nat) i ∧
    (Seed2T0Boundary.t1 a).dest.val.val = (![5,501,0,3,461] : Fin 5 → Nat) i ∧
    (Seed2T0Boundary.t1 a).op = 1 ∧
    (∀ j : I3, finSumFinEquiv ((Seed2T0Boundary.t1 a).rows (.inl j)) =
      (![![4,3,5], ![5,3,4], ![5,3,4], ![5,3,4], ![4,3,5]] : Fin 5 → I3 → Fin 6) i j) ∧
    (∀ j : I3, finSumFinEquiv ((Seed2T0Boundary.t1 a).cols (.inl j)) =
      (![![4,5,3], ![3,5,4], ![3,5,4], ![3,5,4], ![4,5,3]] : Fin 5 → I3 → Fin 6) i j) ∧
    ∀ j : Fin 4, (Seed2T0Boundary.t1 a).winding j =
      (![![0,-1,-1,0], ![1,0,0,0], ![1,0,0,0], ![1,0,0,0], ![0,-1,-1,0]] :
        Fin 5 → Fin 4 → ℤ) i j := by decide +kernel

abbrev releasedTarget (a : Fin 15) : SeedTargetE Id Empty (Fin 1) :=
  .seed (.t1 (Seed2T0Boundary.t1 a).dest (Seed2T0Boundary.t1 a).op
    (Seed2T0Boundary.t1 a).rows (Seed2T0Boundary.t1 a).cols)

/-- Every actual boundary hit in this specified opposite-corner cap must transfer
to its declared target; the hypothesis concerns all real points of the cap. -/
def OppositePhysical (S : Id → Mixed.SeedBallCert) (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (i : Fin 5) : Prop :=
  ∀ (w : Fin 4 → ℝ), (publishedCaps (oppositeCap i)).Hits (S source).r w →
    wnorm w = (S source).r →
    SeedTargetEHolds S Mixed.noRecords E source (releasedTarget (oppositeSlot i)) w

structure FiveTransfers (S : Id → Mixed.SeedBallCert) (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert) : Prop where
  cap11_to5 : OppositePhysical S E 0
  cap18_to501 : OppositePhysical S E 1
  cap19_to0 : OppositePhysical S E 2
  cap21_to3 : OppositePhysical S E 3
  cap23_to461 : OppositePhysical S E 4

private theorem remaining {S : Id → Mixed.SeedBallCert} {E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert}
    (h : FiveTransfers S E) (i : Fin 5) : OppositePhysical S E i := by
  fin_cases i
  · exact h.cap11_to5
  · exact h.cap18_to501
  · exact h.cap19_to0
  · exact h.cap21_to3
  · exact h.cap23_to461

private theorem leading_transfer (m : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert) (hmatches : ExternalMatches (install m other))
    (k : Fin 10) (w : Fin 4 → ℝ)
    (hit : (publishedCaps (Seed2T0Boundary.t1Index (leadingSlot k))).Hits (install m other source).r w)
    (hw : wnorm w = (install m other source).r) :
    SeedTargetEHolds (install m other) Mixed.noRecords E source (releasedTarget (leadingSlot k)) w := by
  obtain ⟨ci, dst, _, op, rows, cols, _⟩ := leading_bindings k
  have hr := Equiv.ext rows
  have hc := Equiv.ext cols
  rw [ci] at hit
  unfold releasedTarget
  rw [dst, op, hr, hc]
  exact Seed2LeadingT1.transfer_shell (install m other) E m (Seed2T0Boundary.at_source m other)
    k (leading_matches m other hmatches k) hw hit

/-- Conditional C2 cover of the original 24-cap seed-2 boundary. Nine T0 and ten leading T1
transfers are consumed from their named producers; the five specified nonlinear transfers remain. -/
def cover (m : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hmatches : ExternalMatches (install m other)) (opposite : FiveTransfers (install m other) E) :
    SeedBoundaryCoverE (install m other) Mixed.noRecords E source := by
  apply Seed2T0Boundary.cover_of_remaining_t1 m other E (t0_matches hmatches)
  intro a w hit hw
  cases slot : classify a with
  | inl k =>
    have ha : leadingSlot k = a := by simpa only [slot, Sum.elim_inl] using classify_at a
    subst a
    exact leading_transfer m other E hmatches k w hit hw
  | inr i =>
    have ha : oppositeSlot i = a := by simpa only [slot, Sum.elim_inr] using classify_at a
    subst a
    rw [(opposite_bindings i).1] at hit
    exact remaining opposite i w hit hw

run_cmd do
  for name in [``external_distinct, ``classify_at, ``leading_bindings, ``opposite_bindings, ``cover] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.Seed2C2Assembly
