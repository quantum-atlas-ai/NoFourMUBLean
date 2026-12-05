from pathlib import Path
from hashlib import sha256
import json,re,subprocess
t=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-intake-20261201')
w=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-library-20261201')
src=w/'QatlibOpenQuestions/OpenQuestions/MUB6'
science=w/'pursuits/mub6/experiments/first-hessian'
def sha(p):return sha256(p.read_bytes()).hexdigest()
log=t/'first-projection-cubic-unit-v2.log'
raw=log.read_text()
if 'WORKSPACE_FAILED' in raw or 'error:' in raw or 'sorryAx' in raw or "'QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic.unit_gap' depends on axioms:" not in raw:
    raise ValueError('strict cubic result missing')
ck=json.loads(re.search(r'LOCAL_CHECKPOINT (\{[^\n]+\})',raw).group(1))['identity']
scope=re.search(r'Running as unit: ([\w.-]+\.scope)',raw).group(1)
journal=subprocess.check_output(['journalctl','--user','--no-pager','-u',scope,'--utc','-o','short-iso']).decode()
m=re.search(r'Consumed (?:(\d+)h )?(?:(\d+)min )?([\d.]+)s CPU time',journal)
if not m:raise ValueError(journal)
cpu=3600*int(m[1] or 0)+60*int(m[2] or 0)+float(m[3])
lines=journal.strip().splitlines()
a={'toolchain':'leanprover/lean4:v4.35.0','command':['qatlib-env','run','--jobs','1','--lean-threads','1','--no-prepare','--','lake','--no-build','lean','.lake/oq-first-predictor/ActualFirstCubicGap.lean'],
'sources':{p.name:sha(p) for p in [src/'SeedAtlasCubicPerturbation.lean',src/'SeedAtlasFirstCubicGap.lean']},
'checked_source_closure_sha256':sha(w/'.lake/oq-first-predictor/ActualFirstCubicGap.lean'),
'assembly':'Source dependency closure in topological order with each module scoped. The aggregate public/exposed section already exposes AtlasAffineTransfer.quad and .axis; their two redundant local exposure attributes were omitted in the assembled probe.',
'exit_code':0,'warning_as_error':True,'allow_local_heavy':False,'cold_modules':0,
'scope_start_utc':lines[0].split()[0].replace('+00:00','Z'),'scope_finish_utc':lines[-1].split()[0].replace('+00:00','Z'),
'systemd_cpu_seconds':cpu,'supervisor_log_sha256':sha(log),'supervisor_checkpoint':ck,
'strict_axiom_audit':['QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic.'+x for x in ('third_formula','perturbation','lineJet_physical','unit_gap')],
'permitted_axioms':['propext','Classical.choice','Quot.sound'],
'hypotheses':'Both real side vectors lie in their prescribed first-center root tubes, all entries of their actual physical center have modulus one, and the real four-direction has Euclidean norm one.',
'left_hand_side':'Norm of the actual projected third predictor derivative minus the explicitly defined center-midpoint, dyadic-inverse and dyadic-direction candidate.',
'bilinear_difference_cap':[68524726885223,1600000000000000],
'trilinear_difference_cap':[2237771870365031,160000000000000000],
'weighted_sum_cap':[22795189935931931,160000000000000000],
'declared_cap':[143,1000]}
(science/'cubic-gap-verification.json').write_text(json.dumps(a,indent=2)+'\n')
print(cpu,ck,sha(science/'cubic-gap-verification.json'))
