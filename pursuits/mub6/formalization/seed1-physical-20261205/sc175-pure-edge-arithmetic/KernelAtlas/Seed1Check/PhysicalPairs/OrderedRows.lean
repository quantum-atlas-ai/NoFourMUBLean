import KernelAtlas.X.SC175.UpperPairs.Decision
import KernelAtlas.Seed1Check.PhysicalPairs.Input
import KernelAtlas.Seed1Check.PhysicalColor.Data
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175.UpperPairs (decision)
open NoFourMUBs.KernelAtlas.Seed1Check.PhysicalColor (orth cross)

/-- Check the released pair in ascending order against the published bit rows and multipliers. -/
noncomputable def checkPair (i : Nat) (o u : Nat → Nat) (j : Nat) : Bool :=
  decision tab cfg pq t2cfg tq2 labs2 orth cross i j (o j) (u j)

/-- The witnesses and kernel check for all neighbors of one released label. -/
structure Row (i : Nat) where
  orth : Nat → Nat
  unbiased : Nat → Nat
  valid : allNat (783 - i) (fun d => checkPair i orth unbiased (i + d)) = true

/-- Every released index in the half-open interval has its physical row proof. -/
def Rows (lo hi : Nat) : Prop := ∀ i, lo ≤ i → i < hi → Nonempty (Row i)

/-- Lift a single checked row to an interval. -/
theorem one {i : Nat} (row : Row i) : Rows i (i + 1) := by
  intro j hlo hhi
  have eq : j = i := by omega
  subst j
  exact ⟨row⟩

/-- Join consecutive verified row intervals without rerunning the integer tests. -/
theorem join {lo mid hi : Nat} (left : Rows lo mid) (right : Rows mid hi) : Rows lo hi := by
  intro i hlo hhi
  by_cases hm : i < mid
  · exact left i hlo hm
  · exact right i (by omega) hhi

/-- Checking a bounded predicate at every index suffices for the integer traversal. -/
private theorem allNat_intro {n : Nat} {f : Nat → Bool} (h : ∀ i < n, f i = true) :
    allNat n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n && allNat n f) = true
    exact Bool.and_eq_true_iff.mpr ⟨h n (by omega), ih (fun i hi => h i (by omega))⟩

def segment (f : Nat → Bool) (start count : Nat) : Prop :=
  allNat count (fun k => f (start+k)) = true

instance (f : Nat → Bool) (start count : Nat) : Decidable (segment f start count) :=
  inferInstanceAs (Decidable (allNat count (fun k => f (start+k)) = true))

/-- Join neighbouring ascending-pair intervals without reducing their checks again. -/
theorem append_segment {f : Nat → Bool} {start a b : Nat}
    (left : segment f start a) (right : segment f (start+a) b) :
    segment f start (a+b) := by
  change allNat (a+b) (fun k => f (start+k)) = true
  apply allNat_intro
  intro k hk
  by_cases first : k < a
  · exact allNat_spec left k first
  · have bound : k-a < b := by omega
    have hit := allNat_spec right (k-a) bound
    rwa [show start+a+(k-a) = start+k by omega] at hit

/-- Every ordered pair of labels has the original physical witnesses. -/
theorem ordered_of_rows (rows : Rows 0 783) (b d : Fin labs2.length) (order : b ≤ d) :
    ∃ o u : Nat, decision tab cfg pq t2cfg tq2 labs2 orth cross b d o u = true := by
  have len : labs2.length = 783 := by decide +kernel
  have bi : b.val < 783 := by simpa only [len] using b.isLt
  have di : d.val < 783 := by simpa only [len] using d.isLt
  have bd : b.val ≤ d.val := order
  obtain ⟨row⟩ := rows b.val (Nat.zero_le _) bi
  have within : d.val - b.val < 783 - b.val := by omega
  have valid := allNat_spec row.valid (d.val - b.val) within
  rw [show b.val + (d.val - b.val) = d.val by omega] at valid
  exact ⟨row.orth d, row.unbiased d, valid⟩

#print axioms ordered_of_rows
run_cmd do
  for ax in ← Lean.collectAxioms ``ordered_of_rows do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
