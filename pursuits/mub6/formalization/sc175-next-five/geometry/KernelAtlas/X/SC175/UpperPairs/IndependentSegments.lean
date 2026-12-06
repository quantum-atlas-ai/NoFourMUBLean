import KernelAtlas.X.SC175.UpperPairs.IndependentRows
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent
open NoFourMUBs.KernelAtlas

def segment (f : Nat → Bool) (start count : Nat) : Prop :=
  allNat count (fun k => f (start+k)) = true

instance (f : Nat → Bool) (start count : Nat) : Decidable (segment f start count) :=
  inferInstanceAs (Decidable (allNat count (fun k => f (start+k)) = true))

private theorem allNat_intro {n : Nat} {f : Nat → Bool} (h : ∀ i < n, f i = true) :
    allNat n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n && allNat n f) = true
    exact Bool.and_eq_true_iff.mpr ⟨h n (by omega), ih (fun i hi => h i (by omega))⟩

theorem append_segment {f : Nat → Bool} {start a b : Nat}
    (left : segment f start a) (right : segment f (start+a) b) :
    segment f start (a+b) := by
  change allNat (a+b) (fun k => f (start+k)) = true
  apply allNat_intro
  intro k hk
  by_cases first : k < a
  · exact allNat_spec left k first
  · have hit := allNat_spec right (k-a) (by omega)
    rwa [show start+a+(k-a)=start+k by omega] at hit

variable {tb : Tab} {c : Cfg} {pq : ParQ} {t : T2Cfg} {tq : TParQ} {labs : List Lab}


/-- Interval of independently verified rows already bound to the final graph. -/
def BoundRows (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ) (labs : List Lab)
    (n : Nat) (oR uR : Nat → Nat) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∃ row : RowCert tb c pq t tq labs n i,
    allNat (n-i) (fun k => agrees oR uR row.keepO row.keepU i (i+k)) = true

theorem bound_one {n i : Nat} {oR uR : Nat → Nat}
    (row : RowCert tb c pq t tq labs n i)
    (graph : allNat (n-i) (fun k => agrees oR uR row.keepO row.keepU i (i+k)) = true) :
    BoundRows tb c pq t tq labs n oR uR i (i+1) := by
  intro j hlo hhi
  have eq : j=i := by omega
  subst j
  exact ⟨row, graph⟩

theorem bound_join {n lo mid hi : Nat} {oR uR : Nat → Nat}
    (left : BoundRows tb c pq t tq labs n oR uR lo mid)
    (right : BoundRows tb c pq t tq labs n oR uR mid hi) :
    BoundRows tb c pq t tq labs n oR uR lo hi := by
  intro i hlo hhi
  by_cases hm : i < mid
  · exact left i hlo hm
  · exact right i (by omega) hhi

theorem ordered_of_bound_rows {n : Nat} {oR uR : Nat → Nat}
    (len : labs.length = n)
    (rows : BoundRows tb c pq t tq labs n oR uR 0 n)
    (b d : Fin labs.length) (order : b ≤ d) :
    ∃ o u, NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.decision tb c pq t tq labs oR uR b d o u = true :=
  ordered_of_rows len (fun i hi => rows i (Nat.zero_le _) hi) b d order

#print axioms ordered_of_bound_rows
run_cmd do
  for decl in [``append_segment, ``bound_one, ``bound_join, ``ordered_of_bound_rows] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent
