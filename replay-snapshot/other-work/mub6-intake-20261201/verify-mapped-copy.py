from hashlib import sha256
from pathlib import Path
import argparse, json, os, stat

p=argparse.ArgumentParser()
p.add_argument('original',type=Path)
p.add_argument('copied',type=Path)
p.add_argument('files',type=Path)
p.add_argument('manifest',type=Path)
a=p.parse_args()

def digest(p):
    out=sha256()
    with p.open('rb') as f:
        while part:=f.read(1024**2):
            out.update(part)
        os.posix_fadvise(f.fileno(),0,0,os.POSIX_FADV_DONTNEED)
    return out.hexdigest()

extra = ['no-four/lakefile.toml','no-four/lake-manifest.json','no-four/lean-toolchain',
         'elan-native/toolchains/leanprover--lean4---v4.33.0-rc2/bin/leanchecker',
         'elan-native/toolchains/leanprover--lean4---v4.33.0-rc2/bin/lean',
         'elan-native/toolchains/leanprover--lean4---v4.33.0-rc2/bin/lake']
paths=sorted(set(a.files.read_text().splitlines())|set(extra))
count=0
size=0
with a.manifest.open('x') as output:
    for name in paths:
        first=a.original/name
        second=a.copied/name
        if not second.resolve().is_relative_to(a.copied):
            raise ValueError(f'input points outside copy: {name}')
        original=digest(first)
        copied=digest(second)
        if original!=copied: raise ValueError(f'mismatched file {name}')
        output.write(f'{original}  {name}\n')
        count+=1
        size+=second.stat().st_size
print(json.dumps({'copied_checked_files':count,'summed_file_bytes':size,
                  'manifest_sha256':digest(a.manifest)}),flush=True)
