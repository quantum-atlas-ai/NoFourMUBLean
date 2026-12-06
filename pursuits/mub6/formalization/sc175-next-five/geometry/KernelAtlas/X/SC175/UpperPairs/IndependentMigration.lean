import KernelAtlas.X.SC175.UpperPairs.IndependentRows
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent
open NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175.UpperPairs (decision)

theorem rowDecision_of_decision {tb : Tab} {c : Cfg} {pq : ParQ} {t : T2Cfg} {tq : TParQ}
    {labs : List Lab} {oR uR : Nat → Nat} {keepO keepU i j o u : Nat}
    (ho : (oR i).testBit j = keepO.testBit j)
    (hor : (oR j).testBit i = keepO.testBit j)
    (hu : (uR i).testBit j = keepU.testBit j)
    (hur : (uR j).testBit i = keepU.testBit j)
    (h : decision tb c pq t tq labs oR uR i j o u = true) :
    rowDecision tb c pq t tq labs keepO keepU i j o u = true := by
  simpa only [decision, rowDecision, ho, hor, hu, hur, Bool.and_self] using h

private theorem allNat_intro {n : Nat} {f : Nat → Bool} (h : ∀ i < n, f i = true) :
    allNat n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n && allNat n f) = true
    exact Bool.and_eq_true_iff.mpr ⟨h n (by omega), ih (fun i hi => h i (by omega))⟩

/-- Existing full-graph row proofs can be migrated without evaluating the
physical rational decisions again. Only the graph bits are checked afresh. -/
noncomputable def migrate {tb : Tab} {c : Cfg} {pq : ParQ} {t : T2Cfg} {tq : TParQ}
    {labs : List Lab} {n i : Nat} {oR uR : Nat → Nat}
    (keepO keepU : Nat) (oh uh : Nat → Nat)
    (physical : allNat (n-i) (fun k =>
      decision tb c pq t tq labs oR uR i (i+k) (oh (i+k)) (uh (i+k))) = true)
    (graph : allNat (n-i) (fun k => agrees oR uR keepO keepU i (i+k)) = true) :
    RowCert tb c pq t tq labs n i where
  keepO := keepO
  keepU := keepU
  orth := oh
  unbiased := uh
  checked := by
    apply allNat_intro
    intro k hk
    have bits := allNat_spec graph k hk
    simp only [agrees, Bool.and_eq_true, beq_iff_eq] at bits
    exact rowDecision_of_decision bits.1.1 bits.1.2 bits.2.1 bits.2.2
      (allNat_spec physical k hk)

#print axioms migrate
run_cmd do
  for ax in ← Lean.collectAxioms ``migrate do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent
