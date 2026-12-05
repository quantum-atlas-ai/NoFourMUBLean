import fcntl,json,subprocess,sys,tomllib
from pathlib import Path
from continue_proofs_dec03 import t,w,done
assert done('sc175-continuous-cohort-Windows33')
base=Path('pursuits/mub6');s=base/'sources/no-four-mubs/materialize_sc175_windows.py';note=base/'notes/sc175-geometric-window-replay.json'
with (t/'local-delivery.lock').open('a') as guard:
    fcntl.flock(guard,fcntl.LOCK_EX)
    a=(w/s).read_text();old='\'defaultTargets = ["SC175Consumer"]\'';new='\'defaultTargets = ["SC175Consumer", "SC175Consumer.Windows33"]\''
    assert a.count(old)==1
    (w/s).write_text(a.replace(old,new))
    fresh=t/'sc175-all-verified-geometry-entry';subprocess.run([sys.executable,'-B',w/s,fresh],check=True,cwd=w)
    geo=fresh/'geometry';config=tomllib.loads((geo/'lakefile.toml').read_text());d=json.loads((w/note).read_bytes());assert set(config['defaultTargets'])==set(d['windows'])
    for m,r in d['windows'].items():
        f=Path(*m.split('.')).with_suffix('.lean')
        assert (geo/f).read_bytes()==(t/'sc175-native-shared-geometry'/f).read_bytes()
    d['default_build_targets']=config['defaultTargets']
    (w/note).write_text(json.dumps(d,indent=2)+'\n')
    ps=[str(s),str(note)]
    for c in (['add','--',*ps],['diff','--cached','--check','--',*ps],['commit','--only','-qm','mub6: make both verified continuous window consumers the default local replay','--',*ps]):subprocess.run(['git',*c],cwd=w,check=True)
