"""Factor the exact 64-bit table at its six distinct original angles if the full operator reduction fails."""
from pathlib import Path
from fractions import Fraction
from continue_proofs_dec03 import t,w,done,build
import ast,re,sys,time
sys.path.insert(0,str(w/'pursuits/mub6/experiments'))
from check_sc175_sigma import field,phase_table,quotient
from split_sc175_sigma import proofs, module, MODULE
canonical=w/'.lake/mub6-upstream';root=canonical/'kernel_atlas/lean/KernelAtlas/X/SC175'
fixed=t/'four-source-checkout-for-continuous-slab/kernel_atlas/lean/KernelAtlas/X/SC175'
orig=(fixed/'Sigma.lean').read_text();ph=phase_table((fixed/'Data.lean').read_text());ep=ast.literal_eval(field(orig,'EPL'))
rational=lambda v: f'(({v.numerator} : ℚ) / {v.denominator})'
coords=[(-x,tuple(ep[a][b])) for a,row in enumerate(ph) for b,x in enumerate(row)]
anchors=sorted(set(coords));assert len(anchors)==6
order=int(field(orig,'nT'));bits=int(field(orig,'p'));eps=quotient(field(orig,'epsP'));assert order==60 and bits==64
cell=f"""private def testAngle (x : ℚ) (z : ℤ × ℤ) : Bool :=
  decide (z = cisRound x {order} {bits}) && decide (|x| / ({order} + 1) ≤ 1 / 2) &&
    decide (cisRem x {order} + 1 / 2 ^ {bits} ≤ {rational(eps)})
"""
def nm(k):return f'angle{k}'
def expr(k):
 x,(u,v)=anchors[k]
 return f'testAngle {rational(x)} ({u}, {v})'
def conjunction(vals):
 acc=vals[0]
 for x in vals[1:]:acc='('+acc+' && '+x+')'
 return acc
grid=conjunction([conjunction([expr(anchors.index(coords[6*i+j])) for j in range(6)]) for i in range(6)])
stage=cell+'\n'+'\n'.join(f'private theorem {nm(i)} : {expr(i)} = true := by decide +kernel\n' for i in range(6))+'\n'
stage+='''/-- The published 64-bit Taylor grid contains only six distinct angle checks. -/
theorem sigmaGrid : epB tabN = true := by
  change '''+grid+' = true\n  simp only ['+', '.join(nm(i) for i in range(6))+''', Bool.and_self]

/-- Recover the original operator bound from its verified grid, squared Gram defect and error budget. -/
theorem e0OK_ : e0OK tabN e0q = true := by
  simp only [e0OK,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨sigmaGrid,by decide +kernel⟩,by decide +kernel⟩
'''
new=module([MODULE+'.SigmaData'],stage);folder=t/'native-operator-six-angles';folder.mkdir(exist_ok=True);(folder/'SigmaOperator.lean').write_text(new)
path=root/'SigmaOperator.lean';baseline=proofs(fixed)['SigmaOperator']
key='four-original-sc175-at-published-radii'
while True:
 if done(key):sys.exit(0)
 f=t/(key+'.exit');log=t/(key+'.log')
 if f.is_file() and log.is_file() and f.stat().st_mtime_ns>=log.stat().st_mtime_ns:
  s=log.read_text()
  if 'SigmaOperator.lean:' in s and ('failed to reduce' in s or 'deep recursion' in s or 'maximum recursion depth' in s):break
 time.sleep(12)
assert path.read_text()==baseline
# Leave all original terms intact in the pinned source and retain both proof layouts locally.
for dest in [path,t/'native-operator-sigma-split/SigmaOperator.lean']:
 assert dest.read_text()==baseline
 tmp=dest.with_suffix('.with-six-angles');tmp.write_text(new);tmp.replace(dest)
# Canonical materialization must reproduce the accepted proof layout when the production consumer seals its receipt.
gen=t/'split_sc175_sigma.py';text=gen.read_text();k='    return output\n'
assert text.count(k)==1
unhook="    output[\"SigmaOperator\"] = "+repr(new)+"\n"
gen.write_text(text.replace(k,unhook+k))
build(key,canonical,['KernelAtlas.X.SC175.PilotSlabBars'],10)
