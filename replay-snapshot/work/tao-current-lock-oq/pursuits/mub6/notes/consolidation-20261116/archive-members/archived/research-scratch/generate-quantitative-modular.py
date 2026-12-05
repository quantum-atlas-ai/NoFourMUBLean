"""Use small private certificate steps instead of one enormous local context."""
from pathlib import Path
# Reuse our exact parser/proof-term translator, but not its output-writing driver.
W=Path('/home/timidly/.qatlas-lean-lib/tmp/pursue-mub6-581-local')
helper=(W/'generate-quantitative.py').read_text().split('C={}; out=')[0]
exec(compile(helper,'generate-quantitative.py:parser','exec'))
exprs={'h'+str(n):e for n,e in inputs.items()}
exprs.update({'g'+n:e.strip() for n,e,_ in blocks})
C={'h'+str(n):1 for n in inputs}; calls=[]; out=[(W/'QuantitativePrelude.lean').read_text()]
order=['r']+[a+str(i) for a in ['x','y'] for i in range(1,6)]
for idx,expr,proof in blocks:
    n=int(idx); key='g'+idx
    if n<5:
        C[key]=1; calls.append(f'  have b{n} : ‖({expr} : ℂ)‖ ≤ (1 : ℝ) * η := by simpa only [one_mul] using h{n}')
        continue
    line=next(x.strip() for x in proof.splitlines() if 'linear_combination' in x)
    comb=parse(line.split('(norm := ring_nf)',1)[1].strip()); ts=terms(comb)
    refs=sorted({r for _,r in ts},key=lambda r:(r[0],int(r[1:])))
    raw=' '.join([expr]+[exprs[r] for r in refs]+[lean(c) for c,_ in ts])
    vs=[v for v in order if re.search(r'\b'+v+r'\b',raw)]
    cvs=[v for v in vs if any(re.search(r'\b'+v+r'\b',lean(c)) for c,_ in ts)]
    total=sum(math.ceil(nb(c)[1])*C[r] for c,r in ts); C[key]=total
    out.append('\nset_option maxHeartbeats 4000000 in\nset_option maxRecDepth 4096 in\n')
    out.append(f'private theorem step{n} ({" ".join(vs)} : ℂ) (η : ℝ)\n')
    needs_root = n not in [5, 8, 27, 64]
    if needs_root and 'r' in vs: out.append('    (hr : r ^ 2 = 3)\n')
    for v in cvs: out.append(f'    ({"hrN" if v=="r" else "hN"+v} : ‖{v}‖ ≤ {2 if v=="r" else 1})\n')
    for r in refs: out.append(f'    (p{r} : ‖({exprs[r]} : ℂ)‖ ≤ ({C[r]} : ℝ) * η)\n')
    out.append(f'    : ‖({expr} : ℂ)‖ ≤ ({total} : ℝ) * η := by\n')
    if needs_root and 'r' in vs: out.append('  have hr3 : r ^ 3 = 3 * r := by\n    calc r ^ 3 = r ^ 2 * r := by ring\n         _ = 3 * r := by rw [hr]\n')
    out.append(f'  let target : ℂ := {expr}\n')
    for r in refs: out.append(f'  let {r} : ℂ := {exprs[r]}\n')
    out.append('  have eid : target = '+lean(comb)+' := by\n    dsimp only [target, '+', '.join(refs)+']\n    ring_nf\n')
    if needs_root:
        out.append('    norm_num ['+('hr, hr3, ' if 'r' in vs else '')+'Complex.I_sq]\n')
        if n != 65: out.append('    ring\n')
    bt=[]; bp=[]
    for j,(c,r) in enumerate(ts):
        b,v,p=nb(c); cmax=math.ceil(v)
        out.append(f'  have c{j} : ‖({lean(c)} : ℂ)‖ ≤ ({cmax} : ℝ) := by\n    calc\n      ‖({lean(c)} : ℂ)‖ ≤ {b} := {p}\n      _ ≤ {cmax} := by norm_num\n')
        bt.append(f'({cmax} * ({C[r]} * η))'); bp.append(f'(nb_mul c{j} p{r})')
    bound=bt[0]; boundproof=bp[0]
    for t,p in zip(bt[1:],bp[1:]): bound='('+bound+' + '+t+')'; boundproof='(nb_add '+boundproof+' '+p+')'
    out.append(f'  change ‖target‖ ≤ {total} * η\n  rw [eid]\n  calc\n    _ ≤ {bound} := {boundproof}\n    _ = {total} * η := by ring\n')
    args=vs+['η']+(['hr'] if needs_root and 'r' in vs else [])+['hrN' if v=='r' else 'hN'+v for v in cvs]
    for r in refs:
        args.append('(by simpa only [one_mul] using '+r+')' if r[0]=='h' else 'b'+r[1:])
    calls.append(f'  have b{n} := step{n} '+' '.join(args))
    # Scratch progress is tied to completed declarations, not a sleeping lease.
    out.append(f'#check step{n}\n')
vars=' '.join(order)
out.append('\n/-- Every accepted approximation has an explicitly bounded residual. -/\ntheorem certificate_barrier ('+vars+' : ℂ) (η : ℝ)\n    (hr : r ^ 2 = 3) (hrN : ‖r‖ ≤ 2)\n')
for a in ['x','y']:
    for i in range(2 if a == 'x' else 1,6): out.append(f'    (hN{a}{i} : ‖{a}{i}‖ ≤ 1)\n')
for i in range(15): out.append(f'    (h{i} : ‖({inputs[i]} : ℂ)‖ ≤ η)\n')
out.append(f'    : (1 : ℝ) ≤ {C["g65"]} * η := by\n'+'\n'.join(calls)+'\n  simpa only [norm_one] using b65\n\nend QuantumAlgorithm.Papers.McNultyWeigert2012.Quantitative\n#print axioms QuantumAlgorithm.Papers.McNultyWeigert2012.Quantitative.certificate_barrier\n')
(W/'CanonicalQuantitativeModularProbe.lean').write_text(''.join(out))
print('MODULAR_BARRIER',C['g65'],'BYTES',len(''.join(out)))
