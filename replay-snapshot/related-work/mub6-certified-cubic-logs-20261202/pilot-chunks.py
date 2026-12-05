from pathlib import Path
import sys,json
import export_seed0_native_hints_split as f
up,src,path,reference=map(Path,sys.argv[1:5])
sys.path.insert(0,str(up/'kernel_atlas/generators'))
import seed_stagec as g
slabs=f.load_slabs(src)
refined=sorted(code for _,items in slabs.values() for code,owner in items.items() if isinstance(owner,list))
assert len(refined)==14
_,args=f.released_record_inputs();cd=f.physical_parameters(g,f.read_atlas()[0],args,None)
with f.gzip.open(f.GEOMETRY,'rt') as h: labels=f.Labels(json.load(h)['labels'])
i,j=0,6
stream,counts,cuts=f.rewrite(cd,(i,j),slabs[i,j],{u:k for k,u in enumerate(refined)},labels,g)
assert stream==json.loads(reference.read_text())
text=f.lean_slab_parts(i,j,stream,cuts).replace('Seed0Native.Slab00_06','Seed0Native.SplitPilot')
path.write_text(text)
print(len(stream), 'words, largest elementary bin',max(b-a for a,b in zip(cuts,cuts[1:])), 'leaf proofs',text.count(':= by rfl'))
