"""Propose a norm-bounded replay of the existing, kernel-checked certificate."""
from pathlib import Path
from fractions import Fraction
import ast, re, json, math
R=Path('/home/timidly/qatlas-workspaces/pursue-581')
W=Path('/home/timidly/.qatlas-lean-lib/tmp/pursue-mub6-581-local')
src=R/'QuantumAlgorithm/Papers/OnTheImpossibilityToExtendTriplesOfMutuallyUnbiasedProductBasesInDimensionSix2012/CanonicalCertificate.lean'
s=src.read_text()
inputs={int(i):e for i,e in re.findall(r'^    \(h(\d+) : (.*) = 0\)$',s,re.M)}
assert set(inputs)==set(range(15))
blocks=re.findall(r'^  have g(\d+) : (.*?) = 0 := (.*?)(?=^  have g|^  norm_num at g65)',s,re.M|re.S)
assert len(blocks)>50 and blocks[-1][0]=='65'
def parse(x): return ast.parse(x.replace('Complex.I','ii').replace('^','**'),mode='eval').body
def lean(e):
    if isinstance(e,ast.Name): return 'Complex.I' if e.id=='ii' else e.id
    if isinstance(e,ast.Constant): assert isinstance(e.value,int); return str(e.value)
    if isinstance(e,ast.UnaryOp): assert isinstance(e.op,ast.USub); return '(-'+lean(e.operand)+')'
    if isinstance(e,ast.BinOp):
        op={ast.Add:'+',ast.Sub:'-',ast.Mult:'*',ast.Div:'/',ast.Pow:'^'}[type(e.op)]
        return '('+lean(e.left)+' '+op+' '+lean(e.right)+')'
    raise ValueError(ast.dump(e))
def nb(e):
    if isinstance(e,ast.Constant): return str(abs(e.value)),Fraction(abs(e.value)),'(by norm_num)'
    if isinstance(e,ast.Name):
        return ('2',Fraction(2),'hrN') if e.id=='r' else ('1',Fraction(1),'(by simp)' if e.id=='ii' else 'hN'+e.id)
    if isinstance(e,ast.UnaryOp):
        b,v,p=nb(e.operand); return b,v,'(nb_neg '+p+')'
    if isinstance(e,ast.BinOp):
        a,va,pa=nb(e.left)
        if isinstance(e.op,(ast.Div,ast.Pow)):
            assert isinstance(e.right,ast.Constant) and isinstance(e.right.value,int)
            n=e.right.value; assert n>0
            return ('('+a+('/' if isinstance(e.op,ast.Div) else '^')+str(n)+')', va/n if isinstance(e.op,ast.Div) else va**n, '('+('nb_div' if isinstance(e.op,ast.Div) else 'nb_pow')+' '+pa+' '+str(n)+')')
        b,vb,pb=nb(e.right)
        op='*' if isinstance(e.op,ast.Mult) else '+'
        tag={ast.Add:'nb_add',ast.Sub:'nb_sub',ast.Mult:'nb_mul'}[type(e.op)]
        return '('+a+op+b+')', va*vb if op=='*' else va+vb,'('+tag+' '+pa+' '+pb+')'
    raise ValueError(ast.dump(e))
def terms(e):
    if isinstance(e,ast.BinOp) and isinstance(e.op,ast.Add): return terms(e.left)+terms(e.right)
    assert isinstance(e,ast.BinOp) and isinstance(e.op,ast.Mult) and isinstance(e.right,ast.Name),ast.dump(e)
    assert re.fullmatch('[hg][0-9]+',e.right.id)
    return [(e.left,e.right.id)]
C={}; out=[(W/'QuantitativePrelude.lean').read_text()]
vars='r '+' '.join(a+str(i) for a in ['x','y'] for i in range(1,6))
body=[]
for i in range(15): body.append(f'  let f{i} : ℂ := {inputs[i]}')
body+=['  have hr3 : r ^ 3 = 3 * r := by','    calc r ^ 3 = r ^ 2 * r := by ring','         _ = 3 * r := by rw [hr]']
for idx,expr,proof in blocks:
    n=int(idx); expr=expr.strip(); body.append(f'  let g{n} : ℂ := {expr}')
    if n<5:
        C['g'+idx]=1; body.append(f'  have b{n} : ‖g{n}‖ ≤ (1 : ℝ) * η := by simpa only [g{n}, one_mul] using h{n}'); continue
    line=next(x.strip() for x in proof.splitlines() if 'linear_combination' in x)
    comb=parse(line.split('(norm := ring_nf)',1)[1].strip()); ts=terms(comb)
    combo=lean(comb)
    for i in range(15): combo=re.sub(r'\bh'+str(i)+r'\b','f'+str(i),combo)
    deps=sorted({('f'+r[1:] if r.startswith('h') else r) for _,r in ts})
    body += [f'  have e{n} : g{n} = {combo} := by', '    dsimp only ['+', '.join(['g'+idx]+deps)+']', '    ring_nf', '    all_goals norm_num [hr, hr3, Complex.I_sq]', '    all_goals ring']
    total=0; bterms=[]; bproofs=[]
    for j,(coef,ref) in enumerate(ts):
        cb,val,pr=nb(coef); ceil=math.ceil(val)
        body += [f'  have c{n}_{j} : ‖({lean(coef)} : ℂ)‖ ≤ ({ceil} : ℝ) := by', '    calc',f'      _ ≤ {cb} := {pr}', f'      _ ≤ {ceil} := by norm_num']
        past=1 if ref.startswith('h') else C[ref]; total+=ceil*past
        prior=f'(show ‖f{ref[1:]}‖ ≤ (1 : ℝ) * η from by simpa only [f{ref[1:]}, one_mul] using {ref})' if ref.startswith('h') else 'b'+ref[1:]
        bterms.append(f'({ceil} * ({past} * η))'); bproofs.append(f'(nb_mul c{n}_{j} {prior})')
    C['g'+idx]=total
    bt=bterms[0]; bp=bproofs[0]
    for t,p in zip(bterms[1:],bproofs[1:]): bt='('+bt+' + '+t+')'; bp='(nb_add '+bp+' '+p+')'
    body += [f'  have b{n} : ‖g{n}‖ ≤ ({total} : ℝ) * η := by', f'    rw [e{n}]', '    calc', f'      _ ≤ {bt} := {bp}', f'      _ = {total} * η := by ring']
out+=['\nset_option maxHeartbeats 40000000 in\nset_option maxRecDepth 16384 in\n', '/-- A concrete numerical residual barrier, not an assumed positive gap. -/\n',f'theorem certificate_barrier ({vars} : ℂ) (η : ℝ)\n', '    (hr : r ^ 2 = 3) (hrN : ‖r‖ ≤ 2)\n']
for a in ['x','y']:
    for i in range(1,6): out.append(f'    (hN{a}{i} : ‖{a}{i}‖ ≤ 1)\n')
for i in range(15): out.append(f'    (h{i} : ‖({inputs[i]} : ℂ)‖ ≤ η)\n')
out.append(f'    : (1 : ℝ) ≤ {C["g65"]} * η := by\n')
out.append('\n'.join(body)+'\n')
out.append('  simpa only [g65, norm_one] using b65\n\nend QuantumAlgorithm.Papers.McNultyWeigert2012.Quantitative\n')
out.append('#print axioms QuantumAlgorithm.Papers.McNultyWeigert2012.Quantitative.certificate_barrier\n')
(W/'CanonicalQuantitativeProbe.lean').write_text(''.join(out))
(W/'quantitative-coefficient-bounds.json').write_text(json.dumps(C,indent=2))
print('CERTIFICATE_STEPS',len(blocks),'BARRIER_DENOMINATOR',C['g65'],'SOURCE_BYTES',len(''.join(out)))
