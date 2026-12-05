"""Factor the published natural-number definitions out of their geometric files, preserving their names and bodies."""
import argparse,hashlib,itertools,json,re,shutil,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('upstream',type=Path);p.add_argument('small',type=Path);p.add_argument('overlay',type=Path);opts=p.parse_args()
rev='827b48379bf52fc0272654afe54f682f7eb77036';root='kernel_atlas/lean/KernelAtlas/'
original={};removed={};manifest={}
def load(f):
 raw=subprocess.check_output(['git','-C',str(opts.upstream),'show',rev+':'+root+f+'.lean']).decode();original[f]=raw;removed[f]=[];return raw
sources={f:load(f) for f in ['Bins','Tables','Tangent','Labels','Tangent2K','Tangent2L','X/SC175/Data','X/SC175/T2Data','X/SC175/L2Data']}
base=opts.small/'KernelAtlas/SC175Replay';base.mkdir(parents=True,exist_ok=True)
name_re=r'(?m)^(?:noncomputable )?(?:def|abbrev|structure|inductive) ([a-zA-Z_][\w.\']*)'
def records(f):
 raw=sources[f];res={}
 for m in re.finditer(name_re,raw):
  n=m[1];pos=m.start();i=raw.find('\n',m.end())+1
  while i<len(raw):
   j=raw.find('\n',i);line=raw[i:j if j!=-1 else len(raw)]
   if line.strip() and not line.startswith((' ','\t')):break
   if j==-1:i=len(raw);break
   i=j+1
  end=len(raw[:i].rstrip());text=raw[pos:end];res[n]=(pos,end,text)
 return res
parts={f:records(f) for f in sources}
def take(f,names):
 raw=sources[f];out=[]
 for name in names:
  pos,end,txt=parts[f][name];h=hashlib.sha256(txt.encode()).hexdigest()
  assert raw[pos:end]==txt and (f+':'+name) not in manifest
  manifest[f+':'+name]=h
  # Detach a source docstring together with its declaration, to leave valid original sections.
  before=raw[:pos].rstrip();begin=pos
  if before.endswith('-/'):
   k=before.rfind('/-');
   if k>=0 and before.startswith('/--',k):begin=k
  removed[f].append((begin,end));out.append(txt)
 return '\n\n'.join(out)+'\n\n'
core='''set_option autoImplicit false
local notation "ℕ" => Nat
local notation "I6" => Sum (Fin 3) (Fin 3)
namespace NoFourMUBs.KernelAtlas
noncomputable section

'''
core+=take('Bins','V12 V12.zero V12.add V12.re V12.im CT CT.k CT.v CT.l CT.r Thr Cfg sqd nsq colRej newt dterm frobB rejN rejectB LeafFn'.split())
core+=take('Tables',['idx'])
core+=take('Tangent','mx mn TThr TCfg TCfg.Tp rowv'.split())
core+=take('Labels','Lab wrapE labA labB labQ labS1 labS2 labTest labOK leafL'.split())
core+=take('Tangent2K','ZP zadd zsub zmul zabs znorm zsc sum6N sum6Z max6N all6 sum5N sum4N blenF newtF isqU T2Lv T2Sc T2Cfg Rows sZ wZ JtZ RtZ BtZ NN hfield yZ ymag SqN lin2B scal2B colOf tang2B BinFnH hd tl h5H h4H h3H h2H kidsH stepH allH'.split())
core+=take('Tangent2L','LeafFnH leafLH baseL binL top5L top4L top3L subL'.split())
core+='end\nend NoFourMUBs.KernelAtlas\n';(base/'Numerics.lean').write_text(core)
data='''import KernelAtlas.SC175Replay.Numerics

set_option autoImplicit false
local notation "ℕ" => Nat
namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas

'''
data+=take('X/SC175/Data',[n for n in parts['X/SC175/Data'] if n=='cfg' or re.fullmatch(r'T[1-5]_\d+|L[1-5]',n)])
data+=take('X/SC175/T2Data',['tcfg2','t2cfg'])
data+=take('X/SC175/L2Data',[n for n in parts['X/SC175/L2Data'] if n=='labs2' or n.startswith('lT_') or n=='labT2'])
data+='end NoFourMUBs.KernelAtlas.X.SC175\n';(base/'Data.lean').write_text(data)
for f,intervals in removed.items():
 raw=sources[f];intervals=sorted(intervals)
 assert all(b<=c for (_,b),(c,_) in zip(intervals,intervals[1:]))
 for a,b in reversed(intervals):raw=raw[:a]+raw[b:]
 module='Data' if f.startswith('X/SC175/') else 'Numerics'
 target=opts.overlay/'KernelAtlas'/(f+'.lean');target.parent.mkdir(exist_ok=True,parents=True);target.write_text(f'import KernelAtlas.SC175Replay.{module}\n'+raw)
opts.overlay.mkdir(exist_ok=True);shutil.copytree(base,opts.overlay/'KernelAtlas/SC175Replay',dirs_exist_ok=True)
(opts.small/'declaration-source-sha256.json').write_text(json.dumps(manifest,indent=2)+'\n');print(len(manifest),'original numerical declarations',len(core),len(data),'bytes',flush=True)
