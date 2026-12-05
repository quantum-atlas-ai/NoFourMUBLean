from pathlib import Path
import sys,json
import export_seed0_native_hints_recursive as f
up,src,scratch,joint=map(Path,sys.argv[1:5])
sys.path.insert(0,str(up/'kernel_atlas/generators'))
import seed_stagec as g
slabs=f.load_slabs(src)
refined=sorted(code for _,items in slabs.values() for code,owner in items.items() if isinstance(owner,list))
assert len(refined)==14
_,args=f.released_record_inputs();cd=f.physical_parameters(g,f.read_atlas()[0],args,None)
with f.gzip.open(f.GEOMETRY,'rt') as h: labels=f.Labels(json.load(h)['labels'])
for a,b in [(0,6),(0,8)]:
 cuts_inside={}
 stream,counts,cuts=f.rewrite(cd,(a,b),slabs[a,b],{u:k for k,u in enumerate(refined)},labels,g,cuts_inside)
 ref=scratch/'joined-fixed'/f'native-{a:02}-{b:02}.json'
 assert stream==json.loads(ref.read_text())
 name=f'Slab{a:02}_{b:02}'; txt=f.lean_slab_parts(a,b,stream,cuts,cuts_inside)
 print(name,'words',len(stream),'largest bin',max(y-x for x,y in zip(cuts,cuts[1:])), 'inner reductions',txt.count('apply descend'), flush=True)
 if b==6:
  assert txt==(scratch/'joined-fixed'/f'{name}.lean').read_text()
 else:
  (scratch/'RecursiveSlab00_08.lean').write_text(txt)
  (joint/'MUB6Joint/Seed0Native/Recursive008.lean').write_text(txt.replace('Seed0Native.'+name,'Seed0Native.Recursive008'))
  start=txt.index('private theorem ok_root_11_8_8_b0');stop=txt.index('private theorem ok_root_11_8_9',start)
  constants=txt[:txt.index('private noncomputable def run_root')]
  head=constants.replace('Seed0Native.'+name,'Seed0Native.RecursiveBin')
  (joint/'MUB6Joint/Seed0Native/RecursiveBin.lean').write_text(head+txt[start:stop]+'''#print axioms ok_root_11_8_8
run_cmd do
  for ax in ← Lean.collectAxioms ``ok_root_11_8_8 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.Seed0Native.RecursiveBin
''')
