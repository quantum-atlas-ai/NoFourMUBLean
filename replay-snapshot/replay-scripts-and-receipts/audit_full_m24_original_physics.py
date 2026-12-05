from continue_proofs_dec03 import t,w,r,build,done
from pathlib import Path
import json,hashlib,fcntl,subprocess,re
assert done('tao-independent-031')
base=Path('pursuits/mub6');notes=base/'notes/tao-original-refinements'
m='QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.All24';ns='QatlibOpenQuestions.MUB6.TaoRefined';f=Path(*m.split('.')).with_name('Audit24').with_suffix('.lean')
s='''module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.All24
import Lean.Util.CollectAxioms

/-! Exact domain sizes and the kernel axiom closure of the complete Tao M24 layer.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoRefined.Audit24

example : 32 * level24.parents = 775680 ∧ level24.profiles = 9611 := by decide +kernel
example : PhysicalClassification level24 := All24.physical

#print axioms All24.inputs
#print axioms All24.templates
#print axioms All24.physical
run_cmd do
  for target in #[QQAll24.inputs, QQAll24.templates, QQAll24.physical] do
    for axiomName in ← Lean.collectAxioms target do
      unless #[QQpropext, QQClassical.choice, QQQuot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName}"

end QatlibOpenQuestions.MUB6.TaoRefined.Audit24
'''.replace('QQ',chr(96)*2)
src=r/f
if src.exists():assert src.read_text()==s
else:src.write_text(s)
build('audit-full-tao-m24-original-physical',r,[m.rsplit('.',1)[0]+'.Audit24'],4)
h=lambda x:hashlib.sha256(x.read_bytes()).hexdigest();obj=r/'.lake/build/lib/lean'/f.with_suffix('.olean');tr=json.loads(obj.with_suffix('.trace').read_bytes());assert not tr['synthetic']
logs='\n'.join(x['message'] for x in tr['log']);aud={}
for op in ['inputs','templates','physical']:
 target=ns+'.All24.'+op;x=re.search("'"+re.escape(target)+r"' depends on axioms: \[([^\]]+)\]",logs,re.S)
 ax=[z.strip() for z in x[1].split(',')];assert set(ax)<={'propext','Classical.choice','Quot.sound'};aud[target]=ax
imp=json.loads((r/'.lake/build/ir'/f.with_suffix('.setup.json')).read_bytes())['importArts'];a=[r/v for b in imp[m] for v in b if v.endswith('.olean')];assert len(a)==1
ledger=json.loads((w/notes/'named-local-continuation.json').read_bytes());batch=next(b for b in ledger['batches'] if b['batch']==31)
assert next(i['olean_sha256'] for i in batch['outputs'] if i['module']==m)==h(a[0])
receipt={'source_commit':ledger['source_commit'],'candidates':775680,'templates':9611,'theorem':'PhysicalClassification level24','axioms':aud,'original_layer_olean_sha256':h(a[0]),'audit_module_sha256':h(src),'audit_olean_sha256':h(obj)}
with (t/'local-delivery.lock').open('a') as lk:
 fcntl.flock(lk,fcntl.LOCK_EX);dest=notes/'Audit24.lean';rec=notes/'m24-complete-physical.json';hand=base/'HANDOVER.md';ps=list(map(str,[dest,rec,hand]))
 (w/dest).write_text(s);(w/rec).write_text(json.dumps(receipt,indent=2)+'\n')
 old=(w/hand).read_text();mark='## 本轮已经复验的进展';assert old.count(mark)==1
 msg='Tao 的整层 M24 物理分类已经通过。Lean 在独立审计模块中确认 775,680 个原序候选与 9,611 个物理模板的范围，并读回第 31 批同一个 \x60All24.physical\x60 对象。M48 已按原回执接续。[完整 M24 类型和三个公理审计](notes/tao-original-refinements/m24-complete-physical.json)\n\n'
 (w/hand).write_text(old.replace(mark,msg+mark))
 for c in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: audit the original complete physical Tao M24 classification and both exact index counts','--',*ps]):subprocess.run(['git',*c],cwd=w,check=True)
