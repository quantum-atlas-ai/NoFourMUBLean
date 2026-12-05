"""Replay the original atlas topology with a seed certificate that can use the established Fourier ball."""
import hashlib
from pathlib import Path
import sys
up=Path(sys.argv[1])
dst=Path(sys.argv[2])
dst.mkdir(parents=True,exist_ok=True)
root=up/'lean/NoFourMUBs/SeedAtlas'
def read(name):return (root/(name+'.lean')).read_text()
def sub(s,a,b):
    if s.count(a)!=1:raise ValueError(f'expected one occurrence of {a!r}')
    return s.replace(a,b)
def write(name,s):(dst/(name+'.lean')).write_text(s)
ns='NoFourMUBs.SeedAtlas.Mixed'
original=read('Cert')
start=original.index('structure SeedBallCert where')
field=original.index('  stageC : StageCCert',start)
end=original.index('namespace SeedBallCert',field)
core=original[start:field]+'  method : LocalMethod P U r n t lamF\n\n'
helpers=original[end:original.index('/-- **Stage C exclusion',end)]
dims=['theta0','Mth','r','o','P','U','n','t','lamF','hMth','ht0','hF0','hcol','hfrob','hC1']
tree_type=original[field:end].strip().removeprefix('stageC : ').strip()
old='NoFourMUBs.SeedAtlas.SeedBallCert'
x='''import NoFourMUBs.SeedAtlas.Cert
import NoFourMUBs.SeedAtlas.XShape
import Lean.Util.CollectAxioms

/-! A geometry-preserving alternative to attaching a fresh Stage C tree to each seed.
The Fourier constructor requires the published Fourier exclusion and an explicit containment.
-/
open Matrix Hadamard6 NoFourMUBs.Step2
noncomputable section
namespace NoFourMUBs.SeedAtlas.Mixed
open StageC

/-- Evidence for excluding a quartet on one affine phase enclosure. -/
inductive LocalMethod (P : RMat6) (U : Fin 4 → RMat6) (r n t lamF : ℝ) : Type 1
  | tree (cert : '''+tree_type+''')
  | fourier (exclusion : XExclusion (7/40)) (contain : ∀ w ν, wnorm w ≤ r → frob ν ≤ n →
      ∃ d, IsHorizontal d ∧ frob d ≤ 7/40 ∧
        Equivalent (phaseMat (P+(tang U w+ν))) (phaseMat (F6phase+d)))

/-- All original seed geometry and C1 data, with a choice of proved local exclusion. -/
'''+core+helpers+'\n/-- Recover the pinned certificate when this seed uses a Stage C tree. -/\n'
oldC=tree_type
for k in ('lamF','P','U','r','t','n'):
 import re
 oldC=re.sub(r'\b'+k+r'\b','S.'+k,oldC)
x+=f'def asOriginal (cert : {oldC}) : {old} where\n'+''.join('  '+k+' := S.'+k+'\n' for k in dims)+'  stageC := cert\n\n'
x+=f'/-- Every previously certified seed is accepted with exactly its original chart and Stage C tree. -/\ndef ofOriginal (old : {old}) : SeedBallCert where\n'+''.join('  '+k+' := old.'+k+'\n' for k in dims)+'  method := .tree old.stageC\n\n'
x+='''/-- The two local methods exclude quartet edges on the same matched-matrix image. -/
theorem excludes {K : Mat6} (hK : S.Ball K) : ¬ QuartetEdge K := by
  cases S.method with
  | tree cert => exact (S.asOriginal cert).excludes hK
  | fourier x fits =>
    obtain ⟨w,ν,hw,hn,he⟩ := S.enclosure hK
    obtain ⟨d,hd,small,ef⟩ := fits w ν hw hn
    have link := equivalent_trans he ef
    exact fun h => x d hd small (isHadamard_of_equivalent link hK.1)
      (quartetEdge_of_equivalent link h)

/-- The image also excludes equivalent representatives. -/
theorem excludes_of_equivalent {K M : Mat6} (hK : S.Ball K) (hMK : Equivalent M K) : ¬ QuartetEdge M :=
  fun hq => S.excludes hK (quartetEdge_of_equivalent hMK hq)

#print axioms excludes
run_cmd do
  for ax in ← Lean.collectAxioms ``excludes do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end SeedBallCert
end NoFourMUBs.SeedAtlas.Mixed
'''
write('Core',x)
for mod,dep in [('Transfer','Core'),('Atlas','Transfer'),('EdgeXAtlas','Atlas')]:
 s=read(mod)
 name='NoFourMUBs.SeedAtlas'+('.EdgeX' if mod=='EdgeXAtlas' else '')
 name_new=ns+('.EdgeX' if mod=='EdgeXAtlas' else '')
 s=sub(s,'\nnamespace '+name+'\n','\nnamespace '+name_new+'\n'+('open NoFourMUBs.SeedAtlas.EdgeX\n' if mod=='EdgeXAtlas' else ''))
 s=sub(s,'\nend '+name+'\n','\nend '+name_new+'\n')
 write(mod,'import MUB6Joint.Mixed.'+dep+'\n'+s)
s=(up/'lean/NoFourMUBs/OQ/RecordFree.lean').read_text()
s=sub(s,'import NoFourMUBs.SeedAtlas.EdgeXAtlas','import MUB6Joint.Mixed.EdgeXAtlas')
s=sub(s,'open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.EdgeX','open NoFourMUBs.OQ')
s=sub(s,'namespace NoFourMUBs.OQ','namespace '+ns+'\nopen NoFourMUBs.SeedAtlas.Mixed.EdgeX')
s=sub(s,'end NoFourMUBs.OQ','end '+ns)
write('RecordFree',s)
for f in sorted(dst.glob('*.lean')):print(f.name, hashlib.sha256(f.read_bytes()).hexdigest())
