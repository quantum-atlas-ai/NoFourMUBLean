"""Assemble the currently checked SC175 windows, then consume those same objects in the real geometry."""
import hashlib
import json
import re
import time
from pathlib import Path
from continue_proofs_dec03 import t, build, done

num=t/'sc175-light-qa'
geo=t/'sc175-native-shared-geometry'
prefix='KernelAtlas.X.SC175.Subslabs.'
base=num/'.lake/build/lib/lean/KernelAtlas/X/SC175/Subslabs'
out=t/'sc175-window-cohort'
out.mkdir(exist_ok=True)
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def put(f,b):
    f.parent.mkdir(parents=True,exist_ok=True)
    if f.exists(): assert f.read_bytes()==b,f
    else:f.write_bytes(b)
def trace(name):
    f=base/(name+'.trace'); m=re.fullmatch(r'Cell(\d+)_(\d+)',name)
    i,j=map(int,m.groups())
    decl=f'NoFourMUBs.KernelAtlas.X.SC175.sub2_{i}_{j}'
    d=json.loads(f.read_bytes())
    return (i,j) if not d['synthetic'] and any("'"+decl+"' depends on axioms: [propext]" in a['message'] for a in d['log']) else None
cohort=out/'cells.json'
if not cohort.is_file():
    names=sorted(f.stem for f in base.glob('Cell*.olean') if trace(f.stem))
    cohort.write_text(json.dumps(names,indent=2)+'\n')
names=json.loads(cohort.read_bytes());ids=[trace(n) for n in names]
assert len(set(ids))==len(names)>=32 and all(x is not None for x in ids)
name='Windows'+str(len(names))
ns='NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows'
hdr='set_option autoImplicit false\nset_option warningAsError true\nset_option maxRecDepth 100000\n'
root='KernelAtlas.SC175Replay.'
def audit(decl):
    return f"""#print axioms {decl}
run_cmd do
  for ax in ← Lean.collectAxioms ``{decl} do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
"""
schema='import KernelAtlas.SC175Replay.Data\n\n'+hdr+f'namespace {ns}\nopen NoFourMUBs.KernelAtlas\n\n'+'''
/-- A published pair of root indices together with its full checked integer hint stream. -/
structure Window where
  first : Fin L1.length
  second : Fin L2.length
  checked : ∃ hs, subL cfg t2cfg (leafLH labs2 labT2 408) (L1.get first) (L2.get second) L3 L4 L5 hs = true
'''+f'\nend {ns}\n'
text='\n'.join(['import '+root+'Window',*['import '+prefix+n for n in names],'import Lean.Util.CollectAxioms'])+'\n\n'+hdr
text+='set_option maxHeartbeats 0\n'
text+=f'namespace {ns}.{name}\nopen NoFourMUBs.KernelAtlas\n\n'
text+='''/-- The independently audited windows in released lexicographic root order. -/
noncomputable def windows : List Window :=
  ['''+',\n   '.join(f'⟨⟨{i}, by change {i} < 12; decide⟩, ⟨{j}, by change {j} < 12; decide⟩, ⟨hs_{i}_{j}, sub2_{i}_{j}⟩⟩' for i,j in ids)+']\n\n'
text+=f'/-- Number of distinct published windows in this cohort. -/\ntheorem count : windows.length = {len(ids)} := rfl\n\n'
text+='''/-- The indices of these kernel checks agree with the raw published root coordinates. -/
theorem coordinates : windows.map (fun w => (w.first.val, w.second.val)) =
    ['''+', '.join(f'({a},{b})' for a,b in ids)+'] := rfl\n\n'
text+=f'''/-- Every entry has a full physical tree certificate at the indicated two roots. -/
theorem checked (i : Fin windows.length) :
    ∃ hs, subL cfg t2cfg (leafLH labs2 labT2 408)
      (L1.get (windows.get i).first) (L2.get (windows.get i).second) L3 L4 L5 hs = true :=
  (windows.get i).checked

'''+audit('checked')+f'\nend {ns}.{name}\n'
put(num/'KernelAtlas/SC175Replay/Window.lean',schema.encode())
put(num/('KernelAtlas/SC175Replay/'+name+'.lean'),text.encode())
source='import '+root+name+'''
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

'''+hdr+'set_option maxHeartbeats 0\n'+f'namespace {ns}.{name}\nopen Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas\n\n'
source+='''private theorem params : T2ParOK cfg pq t2cfg tq2 := by decide +kernel
private theorem labels : labTreeOK labs2 labT2 408 = true := by decide +kernel

/-- Original continuous ray coverage throughout every certified window in this cohort. -/
theorem covered (i : Fin windows.length) {rH n r rF K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z, cnorm (Qop ((1 / (2 * Real.pi)) • Pmat tab.pq) z) ≤ K * cnorm z)
    (hKb : K ≤ pq.Kbar) (hr : r ≤ pq.rbar) (hrF : rF ≤ pq.rFbar)
    (hrH : rH ≤ tq2.rHbar) (hn : n ≤ tq2.nbar) (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - (L1.get (windows.get i).first).k / 192| ≤ 2 ^ 3 / 192)
    (h2 : |β m2 - (L2.get (windows.get i).second).k / 192| ≤ 2 ^ 3 / 192)
    (hβ : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    Covered (Pmat tab.pq) (Tmat tcfg2 tq2) rH n r rF cfg.W0 (leafL labs2) β := by
  obtain ⟨hw, a, b, c, d, e⟩ := tabB_spec tabOK
  obtain ⟨_, _, r3, r4, r5⟩ := rootsOK
  obtain ⟨hs, ok⟩ := checked i
  exact subL_sound parOK params hw hK0 hK hKb hr hrF hrH hn
    (leafLH labs2 labT2 408) (leafL labs2) (leafLH_imp labs2 labT2 408 (labTree_mem labels))
    (a _ (List.get_mem _ _)) (b _ (List.get_mem _ _)) c d e r3 r4 r5 ok β h0 h1 h2 hβ

'''+audit('covered')+f'\nend {ns}.{name}\n'
put(geo/('SC175Consumer/'+name+'.lean'),source.encode())
print('Cohort of',len(ids),'original subL proofs, with actual root indices, ready for numeric and geometric composition.',flush=True)
build('sc175-closed-cohort-'+name,num,[root+name],4)
def imports(project,module):
    path=project/'.lake/build/ir'/Path(*module.split('.')).with_suffix('.setup.json')
    return json.loads(path.read_bytes())['importArts']
def object_hash(project,table,mod):
    paths=[p for grp in table[mod] for p in grp if p.endswith('.olean')]
    assert len(paths)==1
    return sha(project/paths[0])
table=imports(num,root+name)
proofs={n:sha(base/(n+'.olean')) for n in names}
assert all(proofs[n]==object_hash(num,table,prefix+n) for n in names)
(out/'bound-objects.json').write_text(json.dumps(proofs,indent=2)+'\n')
while not (t/'shared-geometry-source-binding.json').is_file():time.sleep(20)
build('sc175-continuous-cohort-'+name,geo,['SC175Consumer.'+name],6)
assert object_hash(geo,imports(geo,'SC175Consumer.'+name),root+name)==sha(num/('.lake/build/lib/lean/KernelAtlas/SC175Replay/'+name+'.olean'))
