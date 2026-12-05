import KernelAtlas.X.SC175.UpperPairs.Decision
import KernelAtlas.SC175Replay.EdgeTables
import KernelAtlas.X.SC175.ColorRelaxation.Data
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

/-- Check the released pair in ascending order against the published bit rows and multipliers. -/
noncomputable def checkPair (i : Nat) (o u : Nat → Nat) (j : Nat) : Bool :=
  UpperPairs.decision tab cfg pq t2cfg tq2 labs2 orth cross i j (o j) (u j)

/-- The witnesses and kernel check for all neighbors of one released label. -/
structure Row (i : Nat) where
  orth : Nat → Nat
  unbiased : Nat → Nat
  valid : allNat (408 - i) (fun d => checkPair i orth unbiased (i + d)) = true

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

/-- Combine bounded kernel decisions without importing the continuous edge soundness proofs. -/
theorem checked_ranges {n : Nat} {f : Nat → Bool} (ranges : List (Nat × Nat))
    (cover : allNat n (fun i => ranges.any fun p => decide (p.1 ≤ i ∧ i < p.1 + p.2)) = true)
    (parts : ∀ p ∈ ranges, allNat p.2 (fun i => f (p.1 + i)) = true) : allNat n f = true := by
  apply allNat_intro
  intro i hi
  obtain ⟨p, hp, contains⟩ := List.any_eq_true.mp (allNat_spec cover i hi)
  simp only [decide_eq_true_eq] at contains
  have valid := allNat_spec (parts p hp) (i - p.1) (by omega)
  rwa [show p.1 + (i - p.1) = i by omega] at valid

/-- Every ordered pair of labels has the original physical witnesses. -/
theorem ordered_of_rows (rows : Rows 0 408) (b d : Fin labs2.length) (order : b ≤ d) :
    ∃ o u : Nat, UpperPairs.decision tab cfg pq t2cfg tq2 labs2 orth cross b d o u = true := by
  have len : labs2.length = 408 := by decide +kernel
  have bi : b.val < 408 := by simpa only [len] using b.isLt
  have di : d.val < 408 := by simpa only [len] using d.isLt
  have bd : b.val ≤ d.val := order
  obtain ⟨row⟩ := rows b.val (Nat.zero_le _) bi
  have within : d.val - b.val < 408 - b.val := by omega
  have valid := allNat_spec row.valid (d.val - b.val) within
  rw [show b.val + (d.val - b.val) = d.val by omega] at valid
  exact ⟨row.orth d, row.unbiased d, valid⟩

#print axioms ordered_of_rows
run_cmd do
  for ax in ← Lean.collectAxioms ``ordered_of_rows do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
