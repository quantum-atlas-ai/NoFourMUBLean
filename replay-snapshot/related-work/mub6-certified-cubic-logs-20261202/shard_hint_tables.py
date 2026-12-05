from pathlib import Path
import sys
p=Path(sys.argv[1])
base=Path(sys.argv[2]).read_text()
starter="""private def euTerm (k : ℕ) : Bool :=
  decide (tab.eu k = cisRound (euArg k) tab.nT tab.p) &&
    decide (|euArg k| / (tab.nT+1) ≤ 1/2) &&
    decide (cisRem (euArg k) tab.nT + 1 / 2^tab.p + 1/10^20 ≤ tab.epsU)

private theorem joinNat (f : ℕ → Bool) (n m : ℕ) (first : allNat n f = true)
    (rest : allNat m (fun i => f (n+i)) = true) : allNat (n+m) f = true := by
  induction m with
  | zero => exact first
  | succ m ih =>
    obtain ⟨last,earlier⟩ := Bool.and_eq_true_iff.mp rest
    exact Bool.and_eq_true_iff.mpr ⟨last,ih earlier⟩

"""
parts=[]
for i in range(0,192,4):
 parts.append(f'private theorem euGroup{i} : allNat 4 (fun j => euTerm ({i}+j)) = true := by decide +kernel')
parts+=['private theorem eu_ok : euB tab = true := by','  have h0 : allNat 0 euTerm = true := rfl']
for i in range(0,192,4):parts.append(f'  have h{i+4} := joinNat euTerm {i} 4 h{i} euGroup{i}')
parts+=['  exact h192','private theorem ep_ok : epB tab = true := by decide +kernel']
for i in range(1,6):parts.append(f'private theorem tree{i} : allL L{i} (treeB tab cfg.boff m{i} 3) = true := by decide +kernel')
parts+=['theorem tabOK : tabB tab cfg pq L1 L2 L3 L4 L5 = true := by','  simp only [tabB,eu_ok,ep_ok,tree1,tree2,tree3,tree4,tree5]','  decide +kernel']
old='theorem tabOK : tabB tab cfg pq L1 L2 L3 L4 L5 = true := by decide +kernel'
assert old in base
p.write_text(base.replace(old,starter+'\n'.join(parts)))
