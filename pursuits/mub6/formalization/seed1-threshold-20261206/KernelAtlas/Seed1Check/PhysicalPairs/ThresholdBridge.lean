import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge
import KernelAtlas.Seed1Check.DirectThreshold.Binding
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.Seed1Check.PhysicalColor (orth cross)
open NoFourMUBs.KernelAtlas.Seed1Check.CachedLabels (cache)
open NoFourMUBs.KernelAtlas.Seed1Check.DirectThreshold (cuts valid_for)

def thresholdPair (i : Nat) (o u : Nat → Nat) (j : Nat) : Bool :=
  let A := labs2.getD i labD
  let B := labs2.getD j labD
  let a := CachedJoint.unpack (cache i)
  let b := CachedJoint.unpack (cache j)
  let cut := cuts (A.sn+B.sn)
  (((orth i).testBit j && (orth j).testBit i) || NoFourMUBs.KernelAtlas.DirectThreshold.fastO tab A B cut ||
      CachedJoint.jointOB tab cfg pq t2cfg tq2 A B a b (o j)) &&
  (((cross i).testBit j && (cross j).testBit i) || NoFourMUBs.KernelAtlas.DirectThreshold.fastU tab A B cut ||
      CachedJoint.jointUB tab cfg pq t2cfg tq2 A B a b (u j))

theorem thresholdPair_eq (i : Nat) (o u : Nat → Nat) (j : Nat)
    (hi : i<783) (hj : j<783) : thresholdPair i o u j = cachedPair i o u j := by
  simp only [thresholdPair,cachedPair,NoFourMUBs.KernelAtlas.DirectThreshold.fastO_eq tab pq _ _ _ (valid_for i j hi hj),
    NoFourMUBs.KernelAtlas.DirectThreshold.fastU_eq tab pq _ _ _ (valid_for i j hi hj)]

private theorem threshold_allNat_intro {n : Nat} {f : Nat → Bool}
    (h : ∀ i < n, f i=true) : allNat n f=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n && allNat n f)=true
    exact Bool.and_eq_true_iff.mpr ⟨h _ (by omega),ih (fun i hi => h i (by omega))⟩

theorem threshold_segment (i : Nat) (o u : Nat → Nat) (lo count : Nat)
    (hi : i<783) (hbound : i+lo+count≤783)
    (h : segment (fun k => thresholdPair i o u (i+k)) lo count) :
    segment (fun k => checkPair i o u (i+k)) lo count := by
  apply cached_segment i o u lo count hi hbound
  change allNat count (fun k => cachedPair i o u (i+(lo+k)))=true
  apply threshold_allNat_intro
  intro k hk
  have e := allNat_spec h k hk
  change thresholdPair i o u (i+(lo+k))=true at e
  rwa [thresholdPair_eq i o u _ hi (by omega)] at e

#print axioms threshold_segment
run_cmd do
  for ax in ← Lean.collectAxioms ``threshold_segment do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
