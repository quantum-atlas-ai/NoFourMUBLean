"""Inventory the real T1 cap types in the selected released atlas.

Linear leading-corner transfers do not require nonlinear source jets.
This is an exact source inventory, not verification of the geometric inequalities.
"""
import argparse,hashlib,json
from pathlib import Path
from collections import Counter
from atlas_affine_transfers import read_atlas,ARCHIVE_SHA,leading_orientation

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def screen(atlas,closure):
    raw=read_atlas(atlas);selection=json.loads(closure.read_text())
    assert selection['atlas_sha256']==ARCHIVE_SHA and selection['closure']
    omitted=set(selection['omitted_seeds'])
    rows=[*raw['seeds'],*raw['edge']]
    modes=Counter();linear=[];nonlinear=[];sources=set()
    for src,row in enumerate(rows):
        if src in omitted:continue
        for i,cap in enumerate(row['caps']['caps']):
            g=cap['group_index'];tr=row['transfers'][g]
            if tr['kind']!='T1':continue
            dst=tr['target'];assert dst not in omitted and 0<=dst<len(raw['seeds'])
            wind=tr['wind'];assert len(wind)==4 and all(type(x)==int for x in wind)
            leading=(src<len(raw['seeds']) and sorted(tr['rows'])==[0,1,2] and
                     sorted(tr['cols'])==[0,1,2])
            key=(str(leading),cap.get('mode','polynomial'),str(cap.get('weighted_target',False)),str(src==len(raw['seeds'])))
            modes['/'.join(key)]+=1
            loc=[src,i,g,dst,wind,tr['g'],tr['rows'],tr['cols']]
            if leading:
                assert leading_orientation(row['o'],tr['g'])==raw['seeds'][dst]['o']
                linear.append(loc);sources.add(src)
            else:nonlinear.append(loc)
    assert len(linear)+len(nonlinear)==selection['retained_used_caps']['T1']
    def digest(x):return hashlib.sha256(json.dumps(x,separators=(',',':')).encode()).hexdigest()
    return dict(scope='exact original T1 index inventory only; not geometric or Lean',atlas_sha256=sha(atlas),
        selected_closure_sha256=sha(closure),total=len(linear)+len(nonlinear),linear=len(linear),
        linear_zero_wind=sum(not any(x[4])for x in linear),linear_nonzero_wind=sum(any(x[4])for x in linear),
        linear_sources=len(sources),nonlinear=len(nonlinear),modes=dict(sorted(modes.items())),
        linear_locators_sha256=digest(linear),nonlinear_locators_sha256=digest(nonlinear),
        mode_key='leading/mode/weighted_target/edge_source',
        conclusion='linear leading-corner chart transport is a separate analytic route; numerical inventory does not establish any T1 transfer')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('atlas',type=Path);p.add_argument('closure',type=Path);p.add_argument('out',type=Path)
    a=p.parse_args();r=screen(a.atlas,a.closure);a.out.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps(r,indent=2))
