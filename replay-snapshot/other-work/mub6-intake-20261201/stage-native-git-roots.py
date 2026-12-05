from pathlib import Path
from hashlib import sha1
import json, sys, subprocess, zlib
original, staged=map(Path,sys.argv[1:3])
project=original/'no-four'
repos=[project]+sorted(p for p in (project/'.lake/packages').iterdir() if (p/'.git').is_dir())
def git(cwd,*args):
    return subprocess.check_output(['git','-C',str(cwd),*args])
out=[]
for src in repos:
    dst=staged/src.relative_to(original)
    objects=dst/'.git/objects'
    (objects/'info').mkdir(parents=True,exist_ok=True)
    commit=git(src,'rev-parse','HEAD').decode().strip()
    tree=git(src,'rev-parse','HEAD^{tree}').decode().strip()
    for name,kind in [(commit,'commit'),(tree,'tree')]:
        body=git(src,'cat-file',kind,name)
        data=f'{kind} {len(body)}\0'.encode()+body
        if sha1(data).hexdigest()!=name: raise ValueError(name)
        (objects/name[:2]).mkdir(exist_ok=True)
        (objects/name[:2]/name[2:]).write_bytes(zlib.compress(data))
    (objects/'info'/'alternates').write_text(str(src/'.git/objects')+'\n')
    if git(dst,'rev-parse','HEAD').decode().strip()!=commit: raise ValueError(src)
    if git(dst,'rev-parse','HEAD^{tree}').decode().strip()!=tree: raise ValueError(src)
    out.append({'git_worktree':str(src.relative_to(original)),'commit':commit,'root_tree':tree})
(staged/'verified-git-roots.json').write_text(json.dumps(out,indent=2)+'\n')
print('Git roots preserved:',len(out),flush=True)
