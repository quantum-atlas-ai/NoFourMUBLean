"""Record the independent original arithmetic and the overlap with the full geometric project's native checks."""
from continue_proofs_dec03 import t,w,done
from pathlib import Path
import fcntl,json,hashlib,re,subprocess,time
project=t/'seed0-light-qa';generated=t/'first-source-repro/complete-inputs';base=Path('pursuits/mub6')
note=base/'notes/seed0-arithmetic-replay.json';native=base/'notes/seed0-native-local-continuation.json';hand=base/'HANDOVER.md'
get=lambda p:json.loads(p.read_bytes())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cache=Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts'
objects=project/'.lake/build/lib/lean';root=Path('MUB6Joint/Seed0Native')
byte_map={}
for f in generated.rglob('*.lean'):
    rel=f.relative_to(generated);assert f.read_bytes()==(project/rel).read_bytes();byte_map[str(rel)]=sha(f)
assert len(byte_map)==659 and hashlib.sha256(json.dumps(byte_map,sort_keys=True,separators=(',',':')).encode()).hexdigest()==get(w/note)['generated_sources_sha256']
def scan():
    records={}
    for trp in sorted((objects/root).glob('Slab*.trace')):
        name=trp.stem;src=project/root/(name+'.lean');obj=trp.with_suffix('.olean');tr=get(trp)
        if tr['synthetic'] or not obj.is_file():continue
        decl='MUB6Joint.Seed0Native.'+name+'.checked';msg='\n'.join(s['message'] for s in tr['log'])
        m=re.search("'"+re.escape(decl)+r"' depends on axioms: \[([^\]]*)\]",msg)
        if not m:continue
        ax=[x.strip() for x in m[1].split(',') if x.strip()];assert set(ax)<={'propext','Classical.choice','Quot.sound'}
        ih=[h for k,h in tr['inputs'] if k==str(src.resolve())];assert len(ih)==1 and len(tr['outputs']['o'])==1
        art=cache/tr['outputs']['o'][0];assert art.is_file() and (art.samefile(obj) or sha(art)==sha(obj))
        stream='native-'+name[4:].replace('_','-')+'.json';a=t/'seed0-short'/stream
        assert a.read_bytes()==(t/'seed0-reviewed'/stream).read_bytes()
        assert byte_map[str(root/src.name)]==sha(src)
        records[name]={'theorem':decl,'original_words':len(get(a)),'source_sha256':sha(src),'olean_sha256':sha(obj),'axioms':ax,
            'original_stream_sha256':sha(a),'lake_source_hash':ih[0],'lake_cache_object':art.name}
    return records
while True:
    n=len(list((objects/root).glob('Slab*.olean')))
    prior=get(w/note);prev=prior.get('independent_checked_coordinates',0)
    full=done('first-light-original-all144')
    if n-prev < 12 and not full:time.sleep(60);continue
    data=scan()
    if len(data)-prev < 12 and not full:time.sleep(60);continue
    with (t/'local-delivery.lock').open('a') as lk:
        fcntl.flock(lk,fcntl.LOCK_EX)
        prior=get(w/note);nrec=get(w/native);nr={e['module'].split('.')[-1]:e for e in nrec['slabs']}
        for k in data.keys() & nr.keys():assert data[k]['original_stream_sha256']==nr[k]['stream_sha256']
        for k,old in prior['kernel_checked_examples'].items():assert all(data[k][a]==b for a,b in old.items())
        prior['kernel_checked_examples']=data;prior['independent_checked_coordinates']=len(data)
        prior['original_coordinates_in_either_build']={'native_snapshot':len(nr),'independent_snapshot':len(data),'intersection':len(set(nr)&set(data)),'distinct':len(set(nr)|set(data))}
        if full:
            f=objects/'MUB6Joint/FirstArithmetic/Whole.olean';tr=get(f.with_suffix('.trace'));assert not tr['synthetic']
            l='\n'.join(x['message'] for x in tr['log']);m=re.search(r"'MUB6Joint.Seed0Native.integer_checks' depends on axioms: \[([^\]]*)\]",l);assert m
            ax=[x.strip() for x in m[1].split(',') if x.strip()];assert set(ax)<={'propext','Classical.choice','Quot.sound'}
            assert len(data)==144
            prior['whole_assembly_generates_source_only']=False;prior['whole_native_check']={'theorem':'MUB6Joint.Seed0Native.integer_checks','olean_sha256':sha(f),'axioms':ax}
        (w/note).write_text(json.dumps(prior,indent=2)+'\n')
        h=(w/hand).read_text();pat=r'\d+ 个具名分片已在这个工程通过内核，整树的 `integer_checks` 仍在续验。'
        if not full:replace=f'{len(data)} 个具名分片已在这个工程通过内核，整树的 `integer_checks` 仍在续验。'
        else:replace='144 个具名分片已在这个工程通过内核，整树的 `integer_checks` 已在独立工程核准。'
        h,count=re.subn(pat,replace,h);assert count==1
        (w/hand).write_text(h)
        ps=[str(note),str(hand)];msg=f'mub6: validate {len(data)} first-seed arithmetic slabs against the original hint words'
        for c in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm',msg,'--',*ps]):subprocess.run(['git',*c],cwd=w,check=True)
        print(prior['original_coordinates_in_either_build'],flush=True)
    if full:break
    time.sleep(60)
