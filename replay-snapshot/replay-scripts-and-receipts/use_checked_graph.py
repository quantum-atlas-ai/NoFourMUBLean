"""Splice the closed six-clique proof into the exact release field without changing the physical edge tests."""
import hashlib,json,os,shutil,subprocess,sys,time
from pathlib import Path
w,t=map(Path,sys.argv[1:3]);flag=t/'color-six-accepted.json'
while not flag.is_file():time.sleep(5)
receipt=json.loads(flag.read_bytes());q=t/'sc175-color-proof'
src=q/'KernelAtlas/X/SC175/ColorCertificate'
obj=q/'.lake/build/lib/lean/KernelAtlas/X/SC175/ColorCertificate/Six.olean'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(src/'Six.lean')==receipt['source_sha256'] and sha(obj)==receipt['object_sha256']
source=w/'.lake/mub6-upstream/kernel_atlas/lean/KernelAtlas/X/SC175'
assert sha(source/'Rows2.lean')=='efc53649b260c988e6292ffc055ab206ad482502404dabbb65daa8cbd2a899d3'
real=t.parent/'mub6-intake-20261201/no-four';rev='827b48379bf52fc0272654afe54f682f7eb77036'
original=subprocess.check_output(['git','-C',str(real),'show',rev+':kernel_atlas/lean/KernelAtlas/X/SC175/Graph2.lean'])
f=source/'Graph2.lean';assert f.read_bytes()==original
old=original.decode();clq=''.join(f'import KernelAtlas.X.SC175.Clq{i:02}\n' for i in range(11));assert old.count(clq)==1
updated=old.replace(clq,'import KernelAtlas.X.SC175.ColorCertificate.Released\n')
start=updated.index('  noTwo_of_pairs ',updated.index('theorem cliqueOK2'));end=updated.index('\n\n',start)
updated=updated[:start]+'  ColorCertificate.noTwoReleased'+updated[end:]
assert old[old.index('theorem cliqueOK2'):old.index(' :=\n',old.index('theorem cliqueOK2'))]==updated[updated.index('theorem cliqueOK2'):updated.index(' :=\n',updated.index('theorem cliqueOK2'))]
assert old[old.index('noncomputable def chunks'):]==updated[updated.index('noncomputable def chunks'):]
dest=source/'ColorCertificate';dest.mkdir(exist_ok=True)
for p in src.glob('*.lean'):
 target=dest/p.name
 if target.is_file():assert target.read_bytes()==p.read_bytes()
 else:shutil.copy2(p,target)
shutil.copy2(t/'ColorReleased.lean',dest/'Released.lean')
save=t/'original-Graph2.lean';save.write_bytes(original)
temp=f.with_suffix('.certified-color-stage');temp.write_text(updated);os.replace(temp,f)
(t/'sc175-color-graph-consumer-hashes.json').write_text(json.dumps({'upstream':rev,'before':sha(save),'after':sha(f),'bridge':sha(dest/'Released.lean'),'unchanged_physical_inputs':[sha(source/(n+'.lean')) for n in ['Rows2','Hints2','StageC2']]},indent=2)+'\n')
print('Staged the authentic six-clique field. The original 41 physical row obligations are unchanged.',flush=True)
