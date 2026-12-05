"""Bind centered analytic normal Gram derivatives to the four original phase tables via exact short traces."""
from pathlib import Path
from fractions import Fraction as F
import re,shutil,sys
from continue_proofs_dec03 import t,w,build
p=t/'group00-geometry-qa';stash=t/'pilot-gram-kernel';ex=w/'pursuits/mub6/experiments';sys.path.insert(0,str(ex))
from export_atlas_frozen_basis import vector
from export_atlas_center_trig import pair
from check_seed_atlas_cap_rows import ATLAS
from cover_seed_atlas_spheres import load_cert
source=(ex/'export_wholeball_stored_jacobian.py').read_text()
a=source.index('def data():');b=source.index('\ndef export():',a)
core=source[:b].replace('def data():','def data(raw):').replace('    raw = load_cert(ATLAS)["seeds"][0]\n','')
core=core.replace('round(64*sum(x*y for x,y in zip(a,b)))','round((16384//16)*sum(x*y for x,y in zip(a,b)))').replace('sum(F(x,64)*y for x,y in zip(lcol,mcol))','sum(F(x,16384)*16*y for x,y in zip(lcol,mcol))').replace('for r in left)>320','for r in left)>5*16384');ns={};exec(compile(core,'<release-bound stored normal Jacobian>','exec'),ns)
def put(r,s):
 for d in [p,stash]:
  f=d/r;f.parent.mkdir(parents=True,exist_ok=True)
  if f.exists():assert f.read_text()==s,f
  else:f.write_text(s)
todo=['QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStoredJacobianGeometry'];seen=set()
while todo:
 m=todo.pop()
 if m in seen:continue
 seen.add(m);r=Path(*m.split('.')).with_suffix('.lean')
 if (p/r).exists():continue
 s=(w/r).read_text();put(r,s)
 todo.extend(re.findall(r'^(?:public )?import (QatlibOpenQuestions\.[\w.]+)',s,re.M))
rel=Path('MUB6Joint/PilotGram')
s="""import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStoredJacobianGeometry
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotGram.Physical
open Matrix QatlibOpenQuestions.MUB6.SeedAtlas
open NormalBasis NormalGram StoredJacobian

/-- The physical rectangular derivative has full rank throughout an entrywise neighborhood of the stored phase matrix. -/
theorem frozen_gram (stored : Matrix (Fin 6) (Fin 6) ℚ)
    (data : Matrix P (Fin 6) Short) (ref : Matrix K N ℚ) (left : Matrix N K ℚ)
    (ok : ∀ p k, (data p k).check = true) (angles : ∀ p k, (data p k).angle = angle stored p k)
    (entries : ∀ i j, ref i j = linearGram (fun i k => (data (rowIndex i) k).coeff (isImag i)) i j)
    (box : good left (fun i j => 16*ref i j))
    (q : Matrix (Fin 6) (Fin 6) ℝ) (close : ∀ a b, |q a b - (stored a b : ℝ)| ≤ 1/131072) :
    let A := frozenJac q
    (Aᵀ*A).PosDef ∧ (Aᵀ*A).det ≠ 0 ∧ ((Aᵀ*A)⁻¹*Aᵀ)*A=1 := by
  have ad (p : P) (k : Fin 6) : |angle q p k - ((angle stored p k : ℚ):ℝ)| ≤ 1/32768 := by
    simp only [angle, Rat.cast_add, Rat.cast_sub]
    obtain ⟨a,b⟩ := abs_le.mp (close (rows p).1 k)
    obtain ⟨c,d⟩ := abs_le.mp (close (rows p).1 0)
    obtain ⟨e,f⟩ := abs_le.mp (close (rows p).2 k)
    obtain ⟨g,h⟩ := abs_le.mp (close (rows p).2 0)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let coeff (i : K) (k : Fin 6) : ℚ := (data (rowIndex i) k).coeff (isImag i)
  let physical (i : K) (k : Fin 6) := trigWeight (isImag i) (angle q (rowIndex i) k)
  have weights (i : K) (k : Fin 6) : |(coeff i k : ℝ)-physical i k| ≤ 1/16384 := by
    have tr := (data (rowIndex i) k).sound (ok _ _) (isImag i)
    rw [angles] at tr
    have lip := (weight_lipschitz (isImag i) (angle q (rowIndex i) k)
      ((angle stored (rowIndex i) k : ℚ):ℝ)).trans (ad _ _)
    rw [abs_sub_comm]
    apply (abs_sub_le (physical i k) (trigWeight (isImag i) ((angle stored (rowIndex i) k : ℚ):ℝ)) _).trans
    change _ + _ ≤ (1:ℝ)/16384
    linarith only [lip,tr]
  set a := actualJac q
  have entry (i : K) (j : N) : |(ref i j : ℝ) - a i j| ≤ 1/4096 := by
    rw [entries,linear_cast]
    exact (linearGram_lipschitz (fun i k => (coeff i k : ℝ)) physical _ weights i j).trans (by norm_num)
  have h := gram_scaled box 16 a (by
    intro i j
    change |((16*ref i j : ℚ):ℝ)-16*a i j| ≤ 1/256
    push_cast
    rw [← mul_sub, abs_mul]
    have z := entry i j
    norm_num
    linarith only [z])
  change ((a*frozen)ᵀ*(a*frozen)).PosDef ∧ _ ∧ _
  apply gram_of_preconditioner ((aᵀ*a)⁻¹*aᵀ)
  rw [← Matrix.mul_assoc,h.2.2, Matrix.one_mul]
  exact frozen_det_ne_zero

#print axioms frozen_gram
end MUB6Joint.PilotGram.Physical
"""
put(rel/'Physical.lean',s)
atlas=load_cert(ATLAS)
for n in (2346,2569,2598,2634):
 vals,prs,angles,zs,tr,raw,left=ns['data'](atlas['seeds'][n]);tag=f'Stored{n}';fqn='MUB6Joint.PilotGram.'+tag
 text=['import MUB6Joint.PilotGram.Physical','import Lean.Util.CollectAxioms','','set_option autoImplicit false','set_option warningAsError true','set_option maxHeartbeat'+'s 0','set_option maxRecDepth 100000','namespace '+fqn,'open Matrix QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse','open NormalGram StoredJacobian','']
 def table(name,typ,a):
  text.append(f'private def {name} : {typ} := Matrix.of ![\n  '+',\n  '.join(map(vector,a))+']\n')
 for i,z in enumerate(zs):
  text.append(f'private def t{i} : Short := ⟨({z.numerator}/{z.denominator}), '+', '.join(map(pair,tr[z]))+'⟩')
 table('data','Matrix P (Fin 6) Short',[[f't{zs.index(z)}' for z in row] for row in angles])
 table('raw','Matrix K N ℤ',raw);table('inverseInt','Matrix N K ℤ',left)
 text+=['private def reference (i : K) (j : N) : ℚ := (raw i j : ℚ)/(6*65536)','private def left (i : N) (j : K) : ℚ := (inverseInt i j : ℚ)/16384','',
 f'private theorem angles_ok : ∀ p k, (data p k).angle = angle Group00.seed{n}.phases p k := by decide +kernel',
 'private theorem trace_ok : ∀ p k, (data p k).check = true := by decide +kernel',
 'private theorem entries_ok : ∀ i j, reference i j = linearGram (fun i k => (data (rowIndex i) k).coeff (isImag i)) i j := by decide +kernel',
 'private theorem rank_ok : good left (fun i j => 16*reference i j) := by decide +kernel','',
 '/-- The actual phase derivative on this published pilot has a nonsingular positive Gram throughout the stated box. -/',
 f'theorem physical_gram (q : Matrix (Fin 6) (Fin 6) ℝ) (close : ∀ a b, |q a b - (Group00.seed{n}.phases a b:ℝ)| ≤ 1/131072) :',
 '    let A := frozenJac q','    (Aᵀ*A).PosDef ∧ (Aᵀ*A).det ≠ 0 ∧ ((Aᵀ*A)⁻¹*Aᵀ)*A=1 :=',
 '  Physical.frozen_gram _ data reference left trace_ok angles_ok entries_ok rank_ok q close','',
 '#print axioms physical_gram','run_cmd do','  for ax in ← Lean.collectAxioms '+chr(96)*2+'physical_gram do',
 '    unless #['+', '.join(chr(96)*2+a for a in ['propext','Classical.choice','Quot.sound'])+'].contains ax do throwError "unexpected axiom {ax}"','end '+fqn,'']
 put(rel/(tag+'.lean'),'\n'.join(text));print(n,len(zs),'original trig traces, 630 exact derivative entries',flush=True)
build('pilot-actual-jacobian-calculus',p,['MUB6Joint.PilotGram.Physical'])
for n in (2346,2569,2598,2634):build(f'pilot-actual-frozen-gram-{n}',p,[f'MUB6Joint.PilotGram.Stored{n}'])
