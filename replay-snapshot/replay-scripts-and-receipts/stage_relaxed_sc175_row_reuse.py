"""Reuse original ordered physical proof objects for a checked superset graph."""
from continue_proofs_dec03 import t
from stage_all_relaxed_sc175_edges import AREA, MODULE, lean, put

WIDTH = '.'.join(AREA.parts)
PRELUDE = '''/-- The relaxed rows retain every surviving bit of the released graph. -/
noncomputable def containsRow (i : Nat) : Bool :=
  ((oR2 i ||| orth i) == orth i) && ((uR2 i ||| cross i) == cross i)
'''
IMPORTS = ['KernelAtlas.X.SC175.RowValues', MODULE + '.OrderedRows',
           'Init.Data.Nat.Bitwise.Lemmas', 'Lean.Util.CollectAxioms']


def generate():
    put(AREA / 'ContainsRow.lean', lean(IMPORTS, PRELUDE))
    cases = [(lo, min(16,408-lo)) for lo in range(0,408,16)]
    names = []
    for lo, count in cases:
        name = f'Contains{lo:03d}'
        names.append(name)
        put(AREA / 'Contains' / (name + '.lean'), lean([WIDTH + '.ContainsRow'], f'''
/-- The original row masks are included throughout this finite interval. -/
theorem {name}.checked : allNat {count} (fun i => containsRow ({lo} + i)) = true := by
  decide +kernel
'''))

    ranges = ', '.join(f'({i}, {n})' for i,n in cases)
    members = ' | '.join('rfl' for _ in cases)
    checked = '\n'.join(f'  · exact {name}.checked' for name in names)
    body = f"""
private theorem allIncluded : allNat 408 containsRow = true := by
  apply checked_ranges [{ranges}] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with {members}
{checked}

private theorem include_bits {{a b : Nat}} (h : a ||| b = b) (i : Nat)
    (ha : a.testBit i = true) : b.testBit i = true := by
  have bits := congrArg (fun n : Nat => n.testBit i) h
  simpa only [Nat.testBit_or, ha, Bool.true_or] using bits.symm

private theorem original_bits (i j : Nat) (hi : i < 408) :
    ((oR2 i).testBit j = true → (orth i).testBit j = true) ∧
    ((uR2 i).testBit j = true → (cross i).testBit j = true) := by
  have h := allNat_spec allIncluded i hi
  simp only [containsRow, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨include_bits h.1 j, include_bits h.2 j⟩

private theorem decision_widen (i j o u : Nat) (hi : i < 408) (hj : j < 408)
    (h : UpperPairs.decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 i j o u = true) :
    UpperPairs.decision tab cfg pq t2cfg tq2 labs2 orth cross i j o u = true := by
  have ij := original_bits i j hi
  have ji := original_bits j i hj
  simp only [UpperPairs.decision, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  constructor
  · rcases h.1 with (keep | direct) | joint
    · exact Or.inl (Or.inl ⟨ij.1 keep.1, ji.1 keep.2⟩)
    · exact Or.inl (Or.inr direct)
    · exact Or.inr joint
  · rcases h.2 with (keep | direct) | joint
    · exact Or.inl (Or.inl ⟨ij.2 keep.1, ji.2 keep.2⟩)
    · exact Or.inl (Or.inr direct)
    · exact Or.inr joint

private theorem implication_all {{n : Nat}} {{f g : Nat → Bool}}
    (hf : allNat n f = true)
    (mono : ∀ k < n, f k = true → g k = true) : allNat n g = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n && allNat n f) = true at hf
    change (g n && allNat n g) = true
    have h := Bool.and_eq_true_iff.mp hf
    exact Bool.and_eq_true_iff.mpr ⟨mono n (by omega) h.1,
      ih h.2 (fun k hk => mono k (by omega))⟩

/-- A checked row for the original graph provides the same physical witnesses for the relaxed graph. -/
theorem widen_row {{i : Nat}} (hi : i < 408) (original : UpperPairs.Row i) : Row i := by
  refine ⟨original.orth, original.unbiased, ?_⟩
  apply implication_all original.valid
  intro j hj physical
  exact decision_widen i (i + j) (original.orth (i + j)) (original.unbiased (i + j))
    hi (by omega) physical

/-- Reuse an interval of originally checked rows within the released label range. -/
theorem widen_rows {{lo hi : Nat}} (inside : hi ≤ 408) (rows : UpperPairs.Rows lo hi) :
    Rows lo hi := by
  intro i hlo hhi
  obtain ⟨source⟩ := rows i hlo hhi
  exact ⟨widen_row (by omega) source⟩

#print axioms widen_rows
run_cmd do
  for ax in ← Lean.collectAxioms ``widen_rows do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
"""
    imports = [WIDTH + '.Contains.' + name for name in names]
    imports += ['KernelAtlas.X.SC175.UpperPairs.OrderedRows']
    put(AREA / 'Widen.lean', lean(imports, body))
    print('Staged checked inclusion of all 408 word masks and transport of original physical rows.', flush=True)


if __name__ == '__main__':
    generate()
