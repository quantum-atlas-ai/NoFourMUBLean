from pathlib import Path
v=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-certified-cubic-20261202')
j=v/'.lake/mub6-joint/work/package'
u=v/'.lake/mub6-upstream/lean/NoFourMUBs'
raw=(j/'MUB6Joint/FirstSeed.lean').read_text()
def lines(path,start,end):return '\n'.join(path.read_text().splitlines()[start-1:end])+'\n'
h=j/'.lake/packages/hadamard6_formal/Hadamard6/Basic.lean'
s=u/'SeedAtlas/Seed.lean'
c=u/'SeedAtlas/Cert.lean'
def decl(path,name):
 t=path.read_text(); import re
 m=re.search(r'^(?:(?:noncomputable )?def|abbrev|lemma) '+name+r'(?=\s|\()',t,re.M)
 return t[m.start():].split('\n\n',1)[0]+'\n'
q=raw[raw.index('import QatlibOpenQuestions'):raw.index('namespace MUB6Joint')]+'''
noncomputable section
open Matrix
namespace Hadamard6
'''+lines(h,18,32)+lines(h,51,54)+'''
end Hadamard6
open Hadamard6
namespace NoFourMUBs
abbrev RMat6 := Matrix I6 I6 ℝ
'''+decl(u/'Horizontal.lean','phaseMat')+decl(u/'Transfer.lean','sumsq')+'''
section
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
'''+decl(u/'Transfer.lean','frob')+decl(u/'Transfer.lean','frob_eq_sqrt')+'''
end
namespace Step2
'''+lines(u/'Step2/Statements.lean',28,65)+'''
end Step2
open Step2
namespace SeedAtlas
'''+''.join(decl(s,x) for x in ['wnorm','seedOf','psi','osgn','MatchedO'])+''.join(decl(c,x) for x in ['tang','wind','RowColEquiv','RepO'])+'''
end SeedAtlas
end NoFourMUBs
'''
proof=raw[raw.index('namespace MUB6Joint'):raw.index('#print axioms')]
pos=proof.index('/-- A representative')
sig=lines(s,278,280).split('theorem matchedO_of_signs ')[1].split(' := by')[0]
a,b=sig.split(' : 0 < seedR p ∧ MatchedO o p D')
proof=proof[:pos]+'variable (signed : ∀ '+a+', 0 < seedR p ∧ MatchedO o p D)\ninclude signed\n\n'+proof[pos:]
proof=proof.replace(':= matchedO_of_signs had',':= signed had').replace(':= matches_source rep',':= matches_source signed rep')
(v/'.lake/FirstSeedProbe.lean').write_text(q+proof+'end MUB6Joint.FirstSeed\n')
p=v/'.lake/FirstSeedProbe.lean'
s=p.read_text().replace('import Lean.Util.CollectAxioms','import Mathlib.Analysis.Matrix.Normed\nimport Lean.Util.CollectAxioms')
for n in ('hD','hd','hE','hB','hC'): s=s.replace('('+n+' :','(_'+n+' :')
p.write_text(s)
