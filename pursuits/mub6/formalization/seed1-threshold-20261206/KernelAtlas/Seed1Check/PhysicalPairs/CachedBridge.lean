import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows
import KernelAtlas.Seed1Check.CachedLabels.Binding
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.Seed1Check.PhysicalColor (orth cross)
open NoFourMUBs.KernelAtlas.Seed1Check.CachedLabels (cache binding_eq)

def cachedPair (i : Nat) (o u : Nat → Nat) (j : Nat) : Bool :=
  let A := labs2.getD i labD
  let B := labs2.getD j labD
  let a := CachedJoint.unpack (cache i)
  let b := CachedJoint.unpack (cache j)
  (((orth i).testBit j && (orth j).testBit i) || edgeOB tab pq A B ||
      CachedJoint.jointOB tab cfg pq t2cfg tq2 A B a b (o j)) &&
  (((cross i).testBit j && (cross j).testBit i) || edgeUB tab pq A B ||
      CachedJoint.jointUB tab cfg pq t2cfg tq2 A B a b (u j))

theorem cachedPair_eq (i : Nat) (o u : Nat → Nat) (j : Nat)
    (hi : i < 783) (hj : j < 783) : cachedPair i o u j = checkPair i o u j := by
  simp only [cachedPair,checkPair,NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.decision,
    binding_eq i (Nat.zero_le _) hi,binding_eq j (Nat.zero_le _) hj,
    CachedJoint.unpack_pack,CachedJoint.jointO_eq,CachedJoint.jointU_eq]

private theorem cached_allNat_intro {n : Nat} {f : Nat → Bool}
    (h : ∀ i < n, f i=true) : allNat n f=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n && allNat n f)=true
    exact Bool.and_eq_true_iff.mpr ⟨h _ (by omega),ih (fun i hi => h i (by omega))⟩

/-- The cached segment checks precisely the original ordered pair predicates;
the bound states that both labels belong to the checked original cache. -/
theorem cached_segment (i : Nat) (o u : Nat → Nat) (lo count : Nat)
    (hi : i<783) (hbound : i+lo+count≤783)
    (h : segment (fun k => cachedPair i o u (i+k)) lo count) :
    segment (fun k => checkPair i o u (i+k)) lo count := by
  change allNat count (fun k => checkPair i o u (i+(lo+k)))=true
  apply cached_allNat_intro
  intro k hk
  have e := allNat_spec h k hk
  change cachedPair i o u (i+(lo+k))=true at e
  rwa [cachedPair_eq i o u _ hi (by omega)] at e

#print axioms cached_segment
run_cmd do
  for ax in ← Lean.collectAxioms ``cached_segment do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
