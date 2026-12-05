"""Recover the original hint boundaries of a published Fourier sub-slab for a kernel replay."""
from fractions import Fraction
from itertools import product
import itertools
from pathlib import Path
import collections
import json
import re
import subprocess
import sys

upstream=Path(sys.argv[1]).resolve()
directory=Path(sys.argv[2]);directory.mkdir(exist_ok=True)
all_cells=itertools.product(range(12),repeat=2) if len(sys.argv)==3 else [(int(sys.argv[3]),int(sys.argv[4]))]
rev="827b48379bf52fc0272654afe54f682f7eb77036"
assert subprocess.check_output(["git","-C",str(upstream),"rev-parse","HEAD"],text=True).strip()==rev
subprocess.run(["git","-C",str(upstream),"diff","--exit-code",rev,"--","kernel_atlas/generators"],check=True)
sys.path.insert(0,str(upstream/"kernel_atlas/generators"))
import x_stagec as x
cd=x.SS.checker_data(x.x_data(Fraction(175002,1000000),Fraction(2501,100000),Fraction(12606,100000)))

def process(a,b,out):
    source=subprocess.check_output(["git","-C",str(upstream),"show",f"{rev}:kernel_atlas/lean/KernelAtlas/X/SC175/H2Slab{a:02d}.lean"]).decode()
    name=f"hs_{a}_{b}"
    match=re.search(r"^noncomputable def "+name+r" : List ℕ := unpackL (\d+) (\d+) (.+)$",source,re.M)
    width,count,expr=int(match[1]),int(match[2]),match[3]
    low=re.search(r"0x([0-9a-f]+)",expr)
    number=int(low[1],16)
    for digits,shift in re.findall(r"Nat\.shiftLeft 0x([0-9a-f]+) (\d+)",expr):
        number |= int(digits,16) << int(shift)
    assert x.kpack.split_text(hex(number))==expr
    mask=(1<<width)-1
    hints=[(number>>(width*i))&mask for i in range(count)]
    assert number>>(width*count)==0
    position=0
    counts=collections.Counter()
    children={}
    def visit(depth,nodes):
        nonlocal position
        rows=[cd["W0"]]+[node[1] for node in nodes]
        acc=[sum(col) for col in zip(*rows)]
        if x.KB.reject(cd["par"],depth,acc):
            counts["direct"]+=1
            return
        start=position
        h=hints[position]
        position+=1
        if h%4 in (1,2) and x.KL2.tang2(cd["par"],cd["t2"],depth,h,x.SS.KT2.bin_data(cd["par"],cd["tc"],rows)):
            counts["tangent"]+=1
            return
        if depth==0:
            assert h%4==3 and h//4<408
            counts["label"]+=1
            return
        subseq=[position]
        for child in product(*[(node[2],node[3]) for node in nodes]):
            visit(depth-1,child)
            subseq.append(position)
        if position-start>256:
            children[f"{depth},{start},{position}"]=subseq

    roots=cd["R5"]
    bounds=[0]
    for nodes in product([roots[0][a]],[roots[1][b]],*roots[2:]):
        visit(3,nodes)
        bounds.append(position)
    assert position==count and len(bounds)==1729
    out.write_text(json.dumps(dict(cell=[a,b],words=hints,cuts=bounds,children=children,counts=counts)))
    print(a,b,count,"words",len(bounds)-1,"root cells,",max(v-u for u,v in zip(bounds,bounds[1:])),"largest root segment",dict(counts),flush=True)

for a,b in all_cells:
    process(a,b,directory/f"Cell{a:02}_{b:02}.json")
