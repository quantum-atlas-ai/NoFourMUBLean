import KernelAtlas.X.SC175.UpperPairs.CachedJoint
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.DirectThreshold

noncomputable section

/-- Strict rational-to-integer cuts, preserving equality at the endpoints. -/
theorem above {q : ℚ} {a z : ℤ} (lo : (a:ℚ) ≤ q) (hi : q < (a:ℚ)+1) :
    q < (z:ℚ) ↔ a < z := by
  constructor
  · intro h
    by_cases hn : a < z
    · exact hn
    · have hc : (z:ℚ) ≤ (a:ℚ) := Rat.intCast_le_intCast.mpr (le_of_not_gt hn)
      exact False.elim ((not_lt_of_ge (hc.trans lo)) h)
  · intro h
    have hn : a+1 ≤ z := by omega
    have hc : ((a+1:ℤ):ℚ) ≤ (z:ℚ) := Rat.intCast_le_intCast.mpr hn
    simp only [Int.cast_add,Int.cast_one] at hc
    exact hi.trans_le hc

theorem below {q : ℚ} {a z : ℤ} (lo : (a:ℚ)-1 < q) (hi : q ≤ (a:ℚ)) :
    (z:ℚ) < q ↔ z < a := by
  constructor
  · intro h
    by_cases hn : z < a
    · exact hn
    · have hc : (a:ℚ) ≤ (z:ℚ) := Rat.intCast_le_intCast.mpr (le_of_not_gt hn)
      exact False.elim ((not_lt_of_ge (hi.trans hc)) h)
  · intro h
    have hn : z ≤ a-1 := by omega
    have hc : (z:ℚ) ≤ ((a-1:ℤ):ℚ) := Rat.intCast_le_intCast.mpr hn
    simp only [Int.cast_sub,Int.cast_one] at hc
    exact hc.trans_lt lo

structure Threshold where
  orthFloor : Int
  crossHiFloor : Int
  crossLoCeil : Int
  crossLoEnabled : Bool

def correction (tb : Tab) (pq : ParQ) (sum : Nat) : ℚ :=
  2 * pq.pihi * pq.s6hi * ((sum:ℚ) / 2 ^ 30) + 6 * tb.epsU

theorem correction_eq (tb : Tab) (pq : ParQ) (a b : Lab) :
    correction tb pq (a.sn+b.sn) = edgeC tb pq a b := by
  simp only [correction,edgeC,Nat.cast_add]

def orthCut (tb : Tab) (pq : ParQ) (sum : Nat) : ℚ :=
  (correction tb pq sum * 2 ^ tb.p)^2
def crossHi (tb : Tab) (pq : ParQ) (sum : Nat) : ℚ :=
  ((pq.s6hi+correction tb pq sum) * 2 ^ tb.p)^2
def crossLo (tb : Tab) (pq : ParQ) (sum : Nat) : ℚ :=
  ((pq.s6lo-correction tb pq sum) * 2 ^ tb.p)^2

def Valid (tb : Tab) (pq : ParQ) (s : Nat) (t : Threshold) : Prop :=
  ((t.orthFloor:ℚ) ≤ orthCut tb pq s ∧ orthCut tb pq s < (t.orthFloor:ℚ)+1) ∧
  ((t.crossHiFloor:ℚ) ≤ crossHi tb pq s ∧ crossHi tb pq s < (t.crossHiFloor:ℚ)+1) ∧
  ((t.crossLoCeil:ℚ)-1 < crossLo tb pq s ∧ crossLo tb pq s ≤ (t.crossLoCeil:ℚ)) ∧
  t.crossLoEnabled = decide (0 < pq.s6lo - correction tb pq s)

instance (tb : Tab) (pq : ParQ) (s : Nat) (t : Threshold) : Decidable (Valid tb pq s t) := by
  unfold Valid
  infer_instance

def fastO (tb : Tab) (a b : Lab) (t : Threshold) : Bool :=
  decide (t.orthFloor < znorm2 (zsum tb a b))
def fastU (tb : Tab) (a b : Lab) (t : Threshold) : Bool :=
  decide (t.crossHiFloor < znorm2 (zsum tb a b)) ||
    (t.crossLoEnabled && decide (znorm2 (zsum tb a b) < t.crossLoCeil))

theorem fastO_eq (tb : Tab) (pq : ParQ) (a b : Lab) (t : Threshold)
    (valid : Valid tb pq (a.sn+b.sn) t) : fastO tb a b t = edgeOB tb pq a b := by
  unfold fastO edgeOB
  have h := above valid.1.1 valid.1.2 (z := znorm2 (zsum tb a b))
  unfold orthCut at h
  rw [correction_eq] at h
  exact decide_eq_decide.mpr h.symm

theorem fastU_eq (tb : Tab) (pq : ParQ) (a b : Lab) (t : Threshold)
    (valid : Valid tb pq (a.sn+b.sn) t) : fastU tb a b t = edgeUB tb pq a b := by
  unfold fastU edgeUB
  have hh := above valid.2.1.1 valid.2.1.2 (z := znorm2 (zsum tb a b))
  have hl := below valid.2.2.1.1 valid.2.2.1.2 (z := znorm2 (zsum tb a b))
  have hg := valid.2.2.2
  unfold crossHi at hh
  unfold crossLo at hl
  rw [correction_eq] at hh hl hg
  simp only [Bool.decide_and, hg, decide_eq_decide.mpr hh.symm, decide_eq_decide.mpr hl.symm]

/-- Fast direct comparisons and the verified label cache still compute the
same predicate, with no alteration to the retained bits or joint hints. -/
def rowDecision (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ)
    (labs : List Lab) (cache : Nat → CachedJoint.Packed) (cuts : Nat → Threshold)
    (keepO keepU i j o u : Nat) : Bool :=
  let A := labs.getD i labD
  let B := labs.getD j labD
  let a := CachedJoint.unpack (cache i)
  let b := CachedJoint.unpack (cache j)
  let cut := cuts (A.sn+B.sn)
  ((keepO.testBit j || fastO tb A B cut || CachedJoint.jointOB tb c pq t tq A B a b o) &&
   (keepU.testBit j || fastU tb A B cut || CachedJoint.jointUB tb c pq t tq A B a b u))

theorem rowDecision_eq (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ)
    (labs : List Lab) (cache : Nat → CachedJoint.Packed) (cuts : Nat → Threshold)
    (keepO keepU i j o u : Nat)
    (valid : Valid tb pq ((labs.getD i labD).sn+(labs.getD j labD).sn)
      (cuts ((labs.getD i labD).sn+(labs.getD j labD).sn))) :
    rowDecision tb c pq t tq labs cache cuts keepO keepU i j o u =
    CachedJoint.rowDecision tb c pq t tq labs cache keepO keepU i j o u := by
  simp only [rowDecision,CachedJoint.rowDecision,fastO_eq tb pq _ _ _ valid,
    fastU_eq tb pq _ _ _ valid]

#print axioms rowDecision_eq
run_cmd do
  for n in [``above,``below,``fastO_eq,``fastU_eq,``rowDecision_eq] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end
end NoFourMUBs.KernelAtlas.DirectThreshold
