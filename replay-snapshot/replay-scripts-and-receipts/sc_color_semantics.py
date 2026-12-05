from pathlib import Path
import json
q=Path('sc175-color-proof');root=q/'KernelAtlas/X/SC175/ColorCertificate';report=json.loads((q/'sc175-color-certificate.json').read_bytes())
ns='NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate'
header='set_option autoImplicit false\nset_option warningAsError true\nset_option maxHeartbeats 0\nnamespace '+ns+'\n';end='end '+ns+'\n'
glue='''private theorem fromRows {p : Nat → Bool} {s n : Nat} (valid : rowsPass p s n = true) :
    ∀ j < n, p (s+j) = true := by
  intro j hj
  exact (List.all_eq_true.mp valid) j (List.mem_range.mpr hj)

private theorem appendRows {p : Nat → Bool} (s a b : Nat)
    (first : ∀ j < a, p (s+j) = true) (next : ∀ j < b, p (s+a+j) = true) :
    ∀ j < a+b, p (s+j) = true := by
  intro j hj
  by_cases h : j < a
  · exact first j h
  · have bound : j-a < b := by omega
    have eqn : s+a+(j-a) = s+j := by omega
    simpa only [eqn] using next (j-a) bound
'''
imports=[];lemmas=[]
for group,op,count,rec in report['exports']:
 for s,k,decl in rec:imports.append('import KernelAtlas.X.SC175.ColorCertificate.'+decl[5:])
 def tree(i,j):
    if j-i==1:
        s,k,decl=rec[i];return s,k,f'(fromRows {decl})'
    m=(i+j)//2;a,n,l=tree(i,m);b,k,r=tree(m,j);assert b==a+n
    return a,n+k,f'(appendRows {a} {n} {k} {l} {r})'
 s,n,term=tree(0,len(rec));assert s==0 and n==count
 lemmas.append(f'private theorem all{group} (j : Nat) (hj : j < {count}) : {op} j = true := by\n  simpa only [Nat.zero_add] using {term} j hj\n')
semantic='''theorem independent {t j : Nat} (ht : t < maskCount) (hj : j < 408)
    (member : (mask t).testBit j = true) : orth j &&& mask t = 0 := by
  have row := allMasks t ht
  have cell := (List.all_eq_true.mp row) j (List.mem_range.mpr hj)
  simpa [maskCheck, member] using cell

theorem cross_symmetric {v j : Nat} (hv : v < 408) (hj : j < 408) :
    (cross v).testBit j = (cross j).testBit v := by
  have cell := (List.all_eq_true.mp (allSym v hv)) j (List.mem_range.mpr hj)
  simpa [symmetryCheck] using cell

theorem in_domain {k j : Nat} (hk : k < 6) (hj : j < 408) :
    (domain k).testBit j = decide (k ≤ rankValue j) := by
  have cell := (List.all_eq_true.mp (allDomains k hk)) j (List.mem_range.mpr hj)
  simpa [domainCheck] using cell

theorem source_cover {v : Nat} (hv : v < 408) : rankValue v < 6 ∧
    (∀ k < 5, choiceIndex (5*v+k) < maskCount) ∧
    ((cross v &&& domain (rankValue v)) ||| covered v) = covered v := by
  have pass := allCovers v hv
  simp only [subsetCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at pass
  refine ⟨pass.1.1, ?_, pass.2⟩
  intro k hk
  have cell := (List.all_eq_true.mp pass.1.2) k (List.mem_range.mpr hk)
  exact of_decide_eq_true cell

run_cmd do
  for d in #[``independent, ``cross_symmetric, ``in_domain, ``source_cover] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
#print axioms source_cover
'''
(root/'Whole.lean').write_text('\n'.join(imports)+'\nimport Lean.Elab.Command\nimport Lean.Util.CollectAxioms\n\n'+header+glue+'\n'+'\n'.join(lemmas)+'\n'+semantic+end)
