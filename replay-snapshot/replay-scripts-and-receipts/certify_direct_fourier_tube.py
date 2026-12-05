"""Generate exact rational normal budgets in the Fourier frame from original witness objects."""
from direct_fourier_tube import *
from continue_proofs_dec03 import q,build,done
import time
from pathlib import Path
import ast
ids='QatlibOpenQuestions.OpenQuestions.MUB6'
ns='QatlibOpenQuestions.MUB6.FourierTube'
out=t/'fourier-tube-original-normal-data';out.mkdir(exist_ok=True)
g=Path(*ids.split('.'))/'FourierTube'
vec=lambda xs:'!['+', '.join(map(str,xs))+']'
def rat(val):return str(val.numerator) if val.denominator==1 else f'({val.numerator}/{val.denominator})'
def upper(v):
 scale=10**6;y=sq(v)*scale**2;return F(1+math.isqrt(y.numerator//y.denominator),scale)
def approx(x):return F(round(x*2**20),2**20)
def parts(v):
 coef=[approx(a) for a in split(v)[0]]
 return coef,[x-dot(coef,z) for x,z in zip(v,zip(*fixed))]
def put(n,s):
 for root in [q/g,out]:
  root.mkdir(exist_ok=True,parents=True);p=root/(n+'.lean')
  if p.is_file():assert p.read_text()==s,p
  else:p.write_text(s)
core="""module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedReuse
import Lean.Util.CollectAxioms

/-! Source-coordinate residuals about the tangent space of the Fourier matrix.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.FourierTube
open FourierSeedReuse

/-- Coefficients of one affine approximation in the fixed Fourier tangent frame and its error budgets. -/
structure Fit where
  base : Fin 4 → ℚ
  slope : Fin 4 → Fin 4 → ℚ
  baseError : ℚ
  slopeError : Fin 4 → ℚ

/-- Each integral generator of the original SC175 frame divided by six, in ordinary six-place order. -/
def axis (k : Fin 4) (i j : Fin 6) : ℚ :=
  let sg : Fin 6 → ℚ := ![1,-1,1,-1,1,-1]
  let al : Fin 6 → ℚ := ![1,-2,1,1,-2,1]
  let be : Fin 6 → ℚ := ![1,1,-2,1,1,-2]
  (![sg i*al j,sg i*be j,al i*sg j,be i*sg j] k)/6

/-- A Fourier tangent in the row and column order of the original seed. -/
def linear (s : Witness) (v : Fin 4 → ℚ) (i j : Fin 6) : ℚ :=
  ∑ k, v k * axis k (s.rows i) (s.cols j)

/-- The original period lift with the fitted tangent subtracted from its center. -/
def residual (s : Witness) (f : Fit) : Witness :=
  { s with phases := fun i j => s.phases i j - linear s f.base i j,
           radius := 0, normal := 7/40 - f.baseError }

/-- Each entry of a tangent residual after removal of the two scalar phase gauges. -/
def slopeGap (s : Witness) (f : Fit) (k : Fin 4) : Square ℚ :=
  centered (fun i j => (s.frame.u i j k : ℚ)/s.frame.den - linear s (f.slope k) i j)

/-- The rational budget for all four fitted coordinates and the original normal deviation. -/
def total (s : Witness) (f : Fit) : ℚ := f.baseError + s.radius*(∑ k, f.slopeError k) + s.normal

/-- Bounds on the original gauge-projected center, four projected directions, and the whole affine normal budget. -/
def checks (s : Witness) (f : Fit) : Bool :=
  (residual s f).check && decide (0 ≤ f.baseError ∧
    (∀ k, 0 ≤ f.slopeError k ∧ (∑ x : Index, (slopeGap s f k x.1 x.2)^2) ≤ (f.slopeError k)^2) ∧
    total s f ≤ 1/50)

/-- The true phase center has the certified error even with the irrational value of π. -/
theorem center_sq (s : Witness) (f : Fit) (ok : checks s f = true) :
    ∑ x : Index, (centered (residual s f).offset x.1 x.2)^2 ≤ (f.baseError : ℝ)^2 := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at ok
  have h := center_bound (residual s f) ok.1
  have b : (residual s f).budget = f.baseError := by simp [residual,Witness.budget]
  rwa [b] at h

/-- All four physical tangent residuals satisfy the individual outward bounds. -/
theorem slope_sq (s : Witness) (f : Fit) (ok : checks s f = true) (k : Fin 4) :
    (∑ x : Index, ((slopeGap s f k x.1 x.2 : ℚ) : ℝ)^2) ≤ (f.slopeError k : ℝ)^2 := by
  simp only [checks, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact_mod_cast (ok.2.2.1 k).2

#print axioms center_sq
#print axioms slope_sq
run_cmd do
  for d in #[``center_sq,``slope_sq] do
    for a in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube
"""
def generate():
 put('Core',core)
 rows=gzip.decompress((w/'pursuits/mub6/notes/fourier-seed-enclosures.json.gz').read_bytes());assert hashlib.sha256(rows).hexdigest()==WITNESS_SHA
 seeds=read_atlas();groups={};notes=[]
 for ind,row in enumerate(json.loads(rows)):
  i=row['index'];seed=seeds[i];r,n=map(decode_dyadic,[seed['r'],seed['n']]);p,d=([decode_dyadic(x) for x in seed[k]] for k in ('P','U'))
  perm=[6*row['rows'][a]+row['columns'][b] for a in range(6) for b in range(6)]
  back=[perm.index(k) for k in range(36)]
  lift=[row['rows'][a]*row['columns'][b]%6+6*row['winding'][6*a+b] for a in range(6) for b in range(6)]
  def centered_at(pi):return center([p[j]-pi*lift[j]/3 for j in back])
  lo=F(314159265358979323846,10**20);hi=lo+F(1,10**20)
  b,v=parts(centered_at(lo));z=[x-dot(b,a) for x,a in zip(centered_at(hi),zip(*fixed))]
  ds=[center([d[4*j+k] for j in back]) for k in range(4)]
  c,vs=zip(*(parts(v) for v in ds));eb=max(upper(v),upper(z));ed=[upper(v) for v in vs]
  assert all(sq(x)<=a*a for x,a in zip([v,z,*vs],[eb,eb,*ed]))
  total=eb+r*sum(ed)+n
  assert total<=F(1,50),(i,total)
  notes.append(dict(seed=i,base_bound=str(eb),slope_bounds=list(map(str,ed)),whole_bound=str(total)))
  block=ind//4;pkg=f'Group{block:02d}'
  h=f'FourierSeedReuse.{pkg}.seed{i}';g1=groups.setdefault(pkg,[])
  g1.append(f"""/-- Dyadic Fourier tangent coordinates of source seed {i}. -/
def fit{i} : Fit where
  base := {vec(map(rat,b))}
  slope := {vec(vec(map(rat,row)) for row in c)}
  baseError := {rat(eb)}
  slopeError := {vec(map(rat,ed))}

/-- Both π endpoints and all four tangent directions of source seed {i} fit the SC175 normal budget. -/
theorem valid{i} : checks {h} fit{i} = true := by decide +kernel

#print axioms valid{i}
run_cmd do
  for a in ← Lean.collectAxioms ``valid{i} do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {{a}}"
""")
 for p,ls in groups.items():
  s=f'''module

public import {ids}.FourierTube.Core
public import {ids}.FourierSeedEnclosures.{p}
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace {ns}.{p}

'''+ '\n'.join(ls)+f'\nend {ns}.{p}\n'
  put(p,s)
 (out/'exact-normal-budgets.json').write_text(json.dumps(notes,indent=2)+'\n')
if __name__=='__main__':
 generate()
 for name in ['Core','Group00',*(f'Group{i:02d}' for i in range(1,25))]:
  if name not in ('Core','Group00'):
   while not any(done(k) for k in ('fourier-source-group00-direct-exclusion','sc175-bounded-all','factored-group00','shared-group00')):
    time.sleep(30)
  if name!='Core':
   src=Path(*ids.split('.'))/'FourierSeedEnclosures'/(name+'.lean')
   if not (q/src).is_file():(q/src).write_bytes((w/src).read_bytes())
  build('fourier-source-tube-'+name,q,[ids+'.FourierTube.'+name],6)
