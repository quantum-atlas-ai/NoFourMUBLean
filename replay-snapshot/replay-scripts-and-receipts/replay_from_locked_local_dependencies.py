from continue_proofs_dec03 import t,env
from pathlib import Path
import sys,subprocess,json
p=t/'sc175-continuous-source-reconstruction/geometry';original=t/'sc175-native-shared-geometry'
d=p/'.lake/packages';d.mkdir(parents=True,exist_ok=True)
git_env=dict(env,GIT_ALLOW_PROTOCOL='file',GIT_LFS_SKIP_SMUDGE='1',GIT_TERMINAL_PROMPT='0')
def head(g):return subprocess.check_output(['git','-C',g,'rev-parse','HEAD'],env=git_env,text=True).strip()
for dep in json.loads((p/'lake-manifest.json').read_bytes())['packages']:
    if dep['type']!='git':continue
    name=dep['name'];source=original/'.lake/packages'/name;dest=d/name
    assert head(source)==dep['rev'],name
    if not dest.exists():
        subprocess.run(['git','-c','core.hooksPath=/dev/null','clone','--local','--no-checkout','--quiet',source,dest],env=git_env,check=True)
        subprocess.run(['git','-C',dest,'-c','core.hooksPath=/dev/null','checkout','--quiet','--detach',dep['rev']],env=git_env,check=True)
        subprocess.run(['git','-C',dest,'remote','set-url','origin',dep['url']],env=git_env,check=True)
    assert head(dest)==dep['rev'],name
print('Ten local locked checkouts supplied to the offline native replay.',flush=True)
subprocess.run([sys.executable,'-Bu',t/'rebuild_portable_dense_geometry.py'],cwd=t,env=env,check=True)
