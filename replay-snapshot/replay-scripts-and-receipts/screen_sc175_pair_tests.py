"""Test whether the same physical sphere obstruction admits simpler sound pair tests on the actual 408 labels."""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
import json,re,subprocess,sys
w,t,up=map(Path,sys.argv[1:4]);sys.path.insert(0,str(w/'pursuits/mub6/experiments'))
from export_stagec_seed0_graph import bits,greedy_cover,saturation_cover
from export_sc175_color_cover import release_graph
from check_seed0_first_order_pair import inputs,SCALE
from seed0_support_graph import pair_witness,rejected
_,O,U=release_graph(up)
rev='827b48379bf52fc0272654afe54f682f7eb77036'
txt=subprocess.check_output(['git','-C',str(up),'show',rev+':kernel_atlas/lean/KernelAtlas/X/SC175/L2Data.lean'],text=True).split('noncomputable def labs2 : List Lab := [')[1].split(']')[0]
labels=[[int(z) for z in row.split(', ')] for row in re.findall('⟨([0-9, ]+)⟩',txt)];assert len(labels)==408 and all(len(L)==6 for L in labels)
digits=[l[:5] for l in labels];rad=[l[5] for l in labels];radii=[(z*SCALE+2**30-1)//2**30 for z in rad]
sys.path.insert(0,str(up/'kernel_atlas/generators'));import x_stagec as x
cd=x.SS.checker_data(x.x_data(Q(175002,1000000),Q(2501,100000),Q(12606,100000)));EU=cd['EU'];par=cd['par'];Z=2**par.p;_,phase=inputs()
# Bounds in the released direct O/U decisions depend only on the sum of the two source label radii.
threshold={}
for a in set(rad):
 for b in set(rad):
  c=2*par.pihi*x.KB.S6HI*Q(a+b,2**30)+6*par.epsU
  threshold[a+b]=[(v*Z)**2 for v in (c,x.KB.S6HI+c,max(0,x.KB.S6LO-c))]
oneO=[0]*408;oneU=[0]*408;twoO=[0]*408;twoU=[0]*408;strengthO=[0]*408;strengthU=[0]*408
for i in range(408):
 for j in range(i,408):
  a=digits[i];b=digits[j];terms=[EU[0],*(EU[(v-u)%192] for v,u in zip(a,b))];N=sum(z[0] for z in terms)**2+sum(z[1] for z in terms)**2
  lo,hi,bot=threshold[rad[i]+rad[j]];eo=lo<N;eu=hi<N or (bot and N<bot)
  firstO,secondO,firstU,secondU=rejected(pair_witness(i,j,radii,digits,phase))
  for target,allow in [(oneO,not eo),(oneU,not eu),(twoO,not(firstO or secondO)),(twoU,not(firstU or secondU)),(strengthO,not(eo or firstO or secondO)),(strengthU,not(eu or firstU or secondU))]:
   if allow:target[i]|=1<<j;target[j]|=1<<i
assert 408**2-sum(v.bit_count() for v in oneO)==113668 and 408**2-sum(v.bit_count() for v in oneU)==52492
assert all(O[i]&~oneO[i]==0 and U[i]&~oneU[i]==0 for i in range(408))
def peel(o,u):
 domain=(1<<408)-1;levels=[]
 while domain:
  keep=domain
  for v in bits(domain):
   scope=u[v]&domain;cs=greedy_cover(o,scope)
   if len(cs)>5:cs=saturation_cover(o,scope)
   if len(cs)<=5:keep^=1<<v
  levels.append(domain.bit_count())
  if keep==domain:return levels,domain
  domain=keep
 return levels,0
result={}
for key,o,u in [('release-direct',oneO,oneU),('second-order',twoO,twoU),('combined',strengthO,strengthU)]:
 levels,left=peel(o,u);print(key,'counts',sum(v.bit_count() for v in o),sum(v.bit_count() for v in u),'domains',levels,'survivors',left.bit_count(),flush=True)
 result[key]={'rounds':levels,'survivors':hex(left),'orth':[hex(v) for v in o],'cross':[hex(v) for v in u]}
(t/'sc175-pair-screen.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
