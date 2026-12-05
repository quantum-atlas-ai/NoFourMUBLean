from itertools import combinations
from pathlib import Path
p=Path('sc175-color-proof/KernelAtlas/X/SC175/ColorCertificate/Pigeon.lean')
n='NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate';names='a b c d e f'.split();pairs=list(combinations(range(6),2))
atoms=[f'({names[i]} == {names[j]})' for i,j in pairs]
right_disjunction=atoms[-1]
for atom in reversed(atoms[:-1]):right_disjunction=f'{atom} || ({right_disjunction})'
lines=['import Lean.Elab.Command','import Lean.Util.CollectAxioms','','set_option autoImplicit false','set_option warningAsError true','set_option maxRecDepth 100000','set_option maxHeartbeats 0',f'namespace {n}','','private def everyFive (p : Nat → Bool) : Bool := (List.range 5).all p','','private theorem atFive {p : Nat → Bool} (h : everyFive p = true) (i : Fin 5) : p i = true :=','  (List.all_eq_true.mp h) i.val (List.mem_range.mpr i.isLt)','','private def repeats (a b c d e f : Nat) : Bool :=','  '+right_disjunction,'','private theorem pigeonTable : '+''.join(f'everyFive (fun {x} => ' for x in names)+'repeats '+' '.join(names)+')'*6+' = true := by decide +kernel','','/-- Among six specified indices at least two have the same one of five colors. -/','theorem repeatSix (f : Fin 6 → Fin 5) : ∃ i j : Fin 6, i ≠ j ∧ f i = f j := by','  have h := '+'(atFive '*6+'pigeonTable'+''.join(f' (f {i}))' for i in range(6)),'  simp only [repeats, Bool.or_eq_true, beq_iff_eq] at h', '  rcases h with '+' | '.join(['h']*len(pairs))]
lines.extend(f'  · exact ⟨{i}, {j}, by decide, Fin.ext h⟩' for i,j in pairs)
lines+=['','#print axioms repeatSix',f'end {n}',''];p.write_text('\n'.join(lines))
