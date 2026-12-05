"""Replay the first source tree with the actual label arithmetic, without importing the full geometric library at every leaf."""
from pathlib import Path
import hashlib,json,re,sys,os,subprocess,time,shutil
w,q,t,e=map(Path,sys.argv[1:5]);p=t/'seed0-light-qa';p.mkdir(exist_ok=True)
sys.path.insert(0,str(w/'pursuits/mub6/experiments'))
from project_sc175_arithmetic import declarations
sha=lambda s:hashlib.sha256(s).hexdigest()
qi=q/'.lake/mub6-joint/work/package/MUB6Joint';oq=Path('QatlibOpenQuestions/OpenQuestions/MUB6')
m=json.loads((t/'group00-geometry-qa/lake-manifest.json').read_bytes());m['name']='Mub6FirstTreeArithmetic'
assert next(z['rev'] for z in m['packages'] if z['name']=='mathlib')=='56a005855ea17e0b0958f73ec801ae140b0a1679'
(p/'lake-manifest.json').write_text(json.dumps(m,indent=2)+'\n')
s=(t/'group00-geometry-qa/lakefile.toml').read_text().replace('Mub6LocalCharts','Mub6FirstTreeArithmetic').replace('name = "QatlibOpenQuestions"','name = "KernelAtlas"');(p/'lakefile.toml').write_text(s);shutil.copy2(w/'lean-toolchain',p/'lean-toolchain')
def put(f,s):
 f=p/f;f.parent.mkdir(parents=True,exist_ok=True);f.write_text(s)
num=Path('KernelAtlas/SC175Replay/Numerics.lean');put(num,(t/'sc175-light-qa'/num).read_text())
source_map={};base='QatlibOpenQuestions.MUB6.'
def selected(file,names):
 text=file.read_text();rec=declarations(text);decls=[]
 for n in names:
  v=rec[n];assert text.count(v)==1
  end=text.index(v)+len(v)
  # An array literal may close at column zero before the following declaration.
  while text[end:].startswith('\n]'):
   end+=2
  v=text[text.index(v):end]
  decls.append(v);source_map[file.name+':'+n]=sha(v.encode())
 return '\n\n'.join(decls)
def content(ns,parts,opens=''):
 return '\n'.join([f'namespace {ns}',opens,'',parts,'',f'end {ns}',''])
def blocks(n,ns,names,opens=''):
 return content(base+ns,selected(w/oq/(n+'.lean'),names.split()),opens)
labels='\n'.join(['import Mathlib.Algebra.BigOperators.Fin','import Mathlib.LinearAlgebra.Matrix.Notation','import Mathlib.Data.Rat.Defs','','set_option autoImplicit false','set_option maxRecDepth 100000','',
 blocks('StageCLabelPair','StageCSupport','PhaseLabel'),blocks('Seed0PhaseLabels','Seed0Support','rawLabels label'),
 blocks('StageCTerminalLabels','StageCTerminal','digit'),blocks('StageCRefinedLabels','StageCRefinedLabels','offsets defect accepts','open StageCTerminal'),
 blocks('StageCRefinedTree','StageCRefinedTree','Ticks Tree slot'),
 blocks('Seed0RefinedCover','Seed0RefinedCover','test block branch catalog','open StageCRefinedTree StageCRefinedLabels Seed0Support'),
 blocks('Seed0HintOwner','Seed0HintOwner','same tagged','open StageCRefinedTree Seed0RefinedCover')])
put('MUB6Joint/FirstArithmetic/Labels.lean',labels)
hdr='import KernelAtlas.SC175Replay.Numerics\nimport MUB6Joint.FirstArithmetic.Labels\nimport Lean.Elab.Command\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nnoncomputable section\n'
src=qi/'HintSeedData.lean';all_defs=declarations(src.read_text());wanted=[k for k in all_defs if k=='cfg' or re.fullmatch(r'T[1-5]_\d+|L[1-5]',k)];assert len(wanted)==66
body=selected(src,wanted)+'\n\n'+selected(qi/'HintTangentData.lean',['tcfg2','t2cfg'])
put('MUB6Joint/FirstArithmetic/Data.lean',hdr+content('NoFourMUBs.KernelAtlas.Seed0Check',body,'open NoFourMUBs.KernelAtlas')+'end\n')
put('MUB6Joint/FirstArithmetic/Owners.lean',hdr+content('MUB6Joint.HintOwners',selected(qi/'HintOwners.lean',['ticks','hinted']),'open NoFourMUBs.KernelAtlas QatlibOpenQuestions.MUB6\nopen QatlibOpenQuestions.MUB6.StageCRefinedTree')+'end\n')
steps=(qi/'HintSteps.lean').read_text();steps=steps.replace('import KernelAtlas.Tangent2L','import MUB6Joint.FirstArithmetic.Data\nimport Lean.Elab.Command')
put('MUB6Joint/FirstArithmetic/Steps.lean',steps)
v='Slab11_02';wordfile='native-11-02.json';digits=(t/'seed0-short'/wordfile).read_bytes();assert digits==(t/'seed0-reviewed'/wordfile).read_bytes()
original=(t/'seed0-short'/(v+'.lean')).read_text();start=original.index('set_option autoImplicit');proof=original[start:];assert 'MUB6Joint.HintOwners.hinted' in proof and '#print axioms checked' in proof
put('MUB6Joint/Seed0Native/'+v+'.lean','import MUB6Joint.FirstArithmetic.Steps\nimport MUB6Joint.FirstArithmetic.Owners\nimport Lean.Util.CollectAxioms\n\n'+proof)
(t/'seed0-light-actual-inputs.json').write_text(json.dumps({'parts':source_map,'upstream_numerical_core_sha256':sha((p/num).read_bytes()),'first_cell':v,'stream_sha256':sha(digits),'words':len(json.loads(digits)),'original_proof_body_sha256':sha(proof.encode())},indent=2)+'\n')
print('Prepared',len(source_map),'original declaration bodies and the unchanged physical proof over',len(json.loads(digits)),'hints',flush=True)
env=dict(os.environ,TMPDIR=str(t),XDG_RUNTIME_DIR='/run/user/1002',DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus',QATLIB_POOL_WAIT_TIMEOUT='172800')
res=['--allow-local-heavy','--jobs','1','--lean-threads','1','--memory-budget','4GiB','--local-pool-cpu','4','--local-pool-mib','24576','--module-timeout','21600','--stage-timeout','604800']
def invoke(key,command):
 with (t/(key+'.log')).open('w') as f:rc=subprocess.call([e,*command],cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT)
 (t/(key+'.exit')).write_text(str(rc)+'\n');return rc
if not (t/'first-light-prepare.exit').exists() or (t/'first-light-prepare.exit').read_text().strip()!='0':
 if invoke('first-light-prepare',['prepare',*res]):sys.exit(1)
while not (t/'sc175-light-cells-Cell07_02.exit').exists():time.sleep(10)
sys.exit(invoke('first-light-physical-1102-closed-literal',['run','--no-prepare',*res,'--','lake','build','MUB6Joint.Seed0Native.'+v]))
