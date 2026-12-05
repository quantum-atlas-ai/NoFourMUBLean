"""Reconstruct the two original four-thousand-word slabs against their published streams."""
import hashlib,json,os,re,shutil,sys
from pathlib import Path
from continue_proofs_dec03 import t,w,build
up=t.parent/'mub6-intake-20261201/no-four'
sys.path[:0]=[str(w/'pursuits/mub6/experiments'),str(up/'kernel_atlas/generators')]
from export_sc175_physical_cell import released_words,physical_parts,physical_source,write_parts,hint_boundaries,source_text
from kpack import split_text
tmp=t/'sc175-segmented-short-repair'
tmp.mkdir(exist_ok=True)
rel=Path('KernelAtlas/X/SC175')
root=tmp/rel
root.mkdir(parents=True,exist_ok=True)
selected=['Cell00_08','Cell00_00']
report={}
for cell in selected:
 a,b=map(int,cell[4:].split('_'))
 record=json.loads((t/'sc175-partitions'/(cell+'.json')).read_bytes())
 source=source_text(up,'X/SC175/H2Slab00')
 decl,width,packed,words=released_words(source,a,b,split_text)
 assert words==record['words'] and len(record['cuts'])==1729
 children={tuple(map(int,k.split(','))):v for k,v in record['children'].items()}
 offsets=hint_boundaries(record['cuts'],children,257)
 write_parts(root,a,b,decl,width,packed,words,offsets,split_text)
 proof=physical_source(a,b,words,record['cuts'],children,source)
 physical_parts(root,a,b,words,proof)
 name='sub2_0_'+str(b)
 statement=next(line.split(' := by')[0] for line in source.splitlines() if line.startswith('theorem '+name+' :'))
 assert statement+' := by\n' in (root/'Subslabs'/(cell+'.lean')).read_text()
 report[cell]={'words':len(words),'statement':statement,'sources':{}}
 for sub in (root/'HintParts'/cell,root/'PhysicalParts'/cell):
  assert list(sub.glob('Part*.lean'))
 files=[*(root/'HintParts'/cell).glob('*.lean'),*(root/'PhysicalParts'/cell).glob('*.lean'),root/'HintData'/(cell+'.lean'),root/'Subslabs'/(cell+'.lean')]
 for f in files:
  rp=f.relative_to(root); report[cell]['sources'][str(rp)]=hashlib.sha256(f.read_bytes()).hexdigest()
  for project in (t/'sc175-light-qa',t/'sc175-factored-release/kernel_atlas/lean'):
   dest=project/rel/rp
   if dest.exists() and dest.read_bytes()==f.read_bytes():continue
   if dest.exists():
    assert rp.parts[0]=='Subslabs' and statement+' := by decide +kernel' in dest.read_text()
    prev=tmp/'originals'/('light' if project.name=='sc175-light-qa' else 'whole')/rp
    prev.parent.mkdir(parents=True,exist_ok=True)
    if not prev.exists():shutil.copy2(dest,prev)
    else:assert prev.read_bytes()==dest.read_bytes()
   dest.parent.mkdir(parents=True,exist_ok=True)
   temp=dest.with_suffix('.lean.segmented');shutil.copy2(f,temp);os.replace(temp,dest)
 print(cell,len(words),'words',len(files),'reproducible modules',flush=True)
(tmp/'sources.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
