from continue_proofs_dec03 import t,w,build,done
from pathlib import Path
import sys
from split_sc175_sigma import proofs,split
up=w/'.lake/mub6-upstream';area=up/'kernel_atlas/lean/KernelAtlas/X/SC175';kit=t/'native-pilot-slab-geometry-sources'
if 'original-rows' not in sys.argv:
    assert not done('four-original-sc175-at-published-radii')
    assert 'Tactic `decide` failed to reduce' in (t/'four-original-sc175-at-published-radii.log').read_text()
    sources=proofs(area);copy=t/'native-operator-sigma-split';copy.mkdir(exist_ok=True)
    for short,s in sources.items():
        f=copy/Path(*short.split('.')).with_suffix('.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_text(s)
    split(area)
    f=kit/'PilotSlabBars.lean';s=f.read_text();a='import KernelAtlas.X.SC175.Sigma\n';assert a in s
    assert (area/f.name).read_text()==s
    s=s.replace(a,'import KernelAtlas.X.SC175.SigmaOperator\n');f.write_text(s);(area/f.name).write_text(s)
    build('four-original-sc175-at-published-radii',up,['KernelAtlas.X.SC175.PilotSlabBars'],10)
else:
    import time
    while not (area/'SigmaCell.lean').is_file():time.sleep(5)
    for p in range(6):
        build('original-sigma-row-'+str(p),up,[f'KernelAtlas.X.SC175.SigmaRows.Row{p}{q}' for q in range(6)],10)
    build('original-sigma-36-physical-rows',up,['KernelAtlas.X.SC175.Sigma'],10)
