from pathlib import Path
import fcntl,hashlib,json,re,subprocess
from continue_proofs_dec03 import t,w,done
src=t/'first-source-repro';actual=t/'seed0-light-qa';regen=src/'complete-inputs'
assert done('first-source-repro-all144') and done('first-light-stage1-segmented')
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
byte_map={}
for f in sorted(regen.rglob('*.lean')):
    r=f.relative_to(regen);assert f.read_bytes()==(actual/r).read_bytes(),r;byte_map[str(r)]=sha(f)
assert len(byte_map)==659
sample={}
for name in ['Slab06_10','Slab11_02','Slab11_01','Slab05_01','Slab04_00','Slab11_00','Slab02_05','Slab02_06']:
    path=Path('MUB6Joint/Seed0Native')/name
    obj=actual/'.lake/build/lib/lean'/path.with_suffix('.olean');tr=json.loads(obj.with_suffix('.trace').read_bytes())
    topic='MUB6Joint.Seed0Native.'+name+'.checked';source=actual/path.with_suffix('.lean')
    log='\n'.join(x['message'] for x in tr['log']);m=re.search("'"+re.escape(topic)+r"' depends on axioms: \[([^\]]*)\]",log)
    assert not tr['synthetic'] and m and obj.stat().st_size
    axs=[v.strip() for v in m[1].split(',') if v.strip()];assert set(axs)<={'propext','Classical.choice','Quot.sound'}
    a,b=name[4:].split('_');words=json.loads((t/'seed0-short'/f'native-{a}-{b}.json').read_bytes())
    sample[name]={'theorem':topic,'original_words':len(words),'source_sha256':sha(source),'olean_sha256':sha(obj),'axioms':axs}
base=Path('pursuits/mub6');notes=base/'notes/seed0-arithmetic-replay.json';doc=base/'HANDOVER.md'
data={'original_144_streams_sha256':'4ead2e5143f0aa529e4a7c1927bd67fae6954a20a548319bef264e52a4130203',
      'original_words':326422,'numerical_source_blocks':86,'regenerated_lean_modules':659,
      'generated_sources_sha256':hashlib.sha256(json.dumps(byte_map,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
      'assembly':'MUB6Joint.FirstArithmetic.Whole.integer_checks','whole_assembly_generates_source_only':True,
      'kernel_checked_examples':sample,'sc175_regression':'All 975 shared numerical declaration bodies and the published source manifest reproduce byte for byte.'}
with (t/'local-delivery.lock').open('a') as lock:
    fcntl.flock(lock,fcntl.LOCK_EX);files=[]
    for n in ('export_seed0_arithmetic.py','project_sc175_arithmetic.py'):
        rel=base/'experiments'/n;f=w/rel
        if f.exists():assert f.read_bytes()==subprocess.check_output(['git','show','HEAD:'+str(rel)],cwd=w)
        f.write_bytes((src/n).read_bytes());files.append(rel)
    (w/notes).write_text(json.dumps(data,indent=2)+'\n');files.append(notes)
    h=(w/doc).read_text();key='## 上一轮交接时的结果';para='首球整数重放的独立工程已从同一套 326,422 个提示词重新生成。659 个 Lean 源文件与实际验证工程逐字相同，其中含 144 个根分片及整树组合源码。8 个具名分片已在这个工程通过内核，整树的 `integer_checks` 仍在续验。共享 SC175 检查器的 975 个声明及原来源清单也复现一致。[生成器](experiments/export_seed0_arithmetic.py) · [源摘要和已验分片](notes/seed0-arithmetic-replay.json)\n\n'
    assert h.count(key)==1 and para not in h;(w/doc).write_text(h.replace(key,para+key));files.append(doc)
    ps=list(map(str,files))
    for args in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: reproduce the complete 144-slab first-seed arithmetic project and retain eight native checks','--',*ps]):
        subprocess.run(['git',*args],cwd=w,check=True)
print('Stored the reproducible full finite assembly and the eight actual source checks.')
