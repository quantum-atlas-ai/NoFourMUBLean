from pathlib import Path
import shutil
t=Path.cwd();d=t/'pilot-signed-physical/MUB6Joint/SideSigns';p=t/'group00-geometry-qa';w=t.parent/'mub6-single-pursuit-20261203'
for name in ['Box.lean','Bounds.lean']:
 f=d/name;s=f.read_text().replace('|*','| *');f.write_text(s)
f=d/'Spectrum.lean';s=f.read_text().replace('import Mathlib.Algebra.BigOperators.Fin','import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentMerge\nimport Mathlib.Algebra.BigOperators.Fin')
i=s.index('private def signaturePoly');j=s.index('/-- Permanent',i);a=s[i:j].replace('plus','Merge.plus').replace('mul','Merge.times').replace('minus even odd','Merge.plus even (neg odd)').replace('conj (','Merge.conjugate (');s=s[:i]+a+s[j:]
i=s.index('private theorem skew_coefficients');j=s.index('private theorem poly_value',i)
s=s[:i]+'''private def skew (p : Terms) : Terms :=
  Merge.plus (Merge.order p) (neg (Merge.conjugate (Merge.order p)))

private theorem skew_eval (χ : Character) (p : Terms) :
    eval χ (skew p) = eval χ p - star (eval χ p) := by
  simp only [skew, Merge.plus_eval, neg_eval, Merge.conjugate_eval, Merge.order_eval, sub_eq_add_neg]

private theorem skew_coefficients : skew signaturePoly = skew tones := by decide +kernel

'''+s[j:]
s=s.replace('mul_eval,plus_eval,minus_eval,conj_eval,var,pow_two','Merge.times_eval,Merge.plus_eval,neg_eval,Merge.conjugate_eval,var,pow_two,sub_eq_add_neg')
s=s.replace('simp only [minus_eval, conj_eval] at hv','simp only [skew_eval] at hv')
i=s.index('  simp [tones, eval, List.map_ofFn');j=s.index('\n\n#print',i)
s=s[:i]+'''  unfold eval tones
  rw [List.map_ofFn, List.sum_ofFn, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((1:ℂ) * Complex.exp ((arg x (modeKey i):ℂ)*Complex.I)).im = _
  rw [one_mul, Complex.exp_ofReal_mul_I_im]'''+s[j:];f.write_text(s)
rel=Path('QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasLaurentMerge.lean');dest=p/rel
if dest.exists():assert dest.read_bytes()==(w/rel).read_bytes()
else:shutil.copy2(w/rel,dest)
for n in ['Spectrum','Box','Bounds']:
 f=d/(n+'.lean');shutil.copy2(f,p/'MUB6Joint/SideSigns'/f.name)
