from pathlib import Path
from continue_proofs_dec03 import t,w,q,r,build,done
import hashlib,json,re,subprocess
p=q/'.lake/mub6-joint/work/package'
ns='MUB6Joint.Seed0Native';rel=Path('MUB6Joint/Seed0Native')
rec=Path('pursuits/mub6/notes/seed0-native-local-continuation.json')
rows=json.loads(subprocess.check_output(['git','show','d299657ef8:'+str(rec)],cwd=w))['slabs']
assert len(rows)==32
sha=lambda z:hashlib.sha256(z.read_bytes()).hexdigest()
ids=[]
for row in rows:
    n=row['module'];f=Path(*n.split('.'));i,j=map(int,n.split('Slab')[-1].split('_'));ids.append((i,j))
    assert sha(p/f.with_suffix('.lean'))==row['source_sha256']
    owners=(p,w/'.lake/mub6-joint/work/package')
    verified=next(z for z in owners if (z/'.lake/build/lib/lean'/f.with_suffix('.olean')).is_file() and sha(z/'.lake/build/lib/lean'/f.with_suffix('.olean'))==row['olean_sha256'])
    assert sha(verified/f.with_suffix('.lean'))==row['source_sha256']
    assert not json.loads((verified/'.lake/build/lib/lean'/f.with_suffix('.trace')).read_bytes())['synthetic']
assert len(set(ids))==32
todo=['QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.AllRows'];seen=set()
while todo:
    n=todo.pop()
    if n in seen:continue
    seen.add(n);f=Path(*n.split('.')).with_suffix('.lean');v=(w/f).read_bytes();assert (r/f).read_bytes()==v
    dst=q/f
    if dst.exists():assert dst.read_bytes()==v
    else:dst.parent.mkdir(exist_ok=True,parents=True);dst.write_bytes(v)
    todo+=re.findall(r'^(?:public )?import (QatlibOpenQuestions\.[\w.]+)',v.decode(),re.M)
assert len(seen)==479
store=t/'native-first-32';store.mkdir(exist_ok=True)
ids.sort()
def add(name,code):
    for f in [p/rel/(name+'.lean'),store/(name+'.lean')]:
        if f.exists():assert f.read_text()==code
        else:f.write_text(code)
s=''.join(f'import {ns}.Slab{i:02}_{j:02}\n' for i,j in ids)
s+='''import MUB6Joint.HintCover
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Cohort32
open Hadamard6 NoFourMUBs NoFourMUBs.StageC
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

/-- Root coordinates together with the full packed first-seed sub-tree replay. -/
structure Window where
  first : Fin L1.length
  second : Fin L2.length
  checked : ∃ hs, subL cfg t2cfg HintOwners.hinted (L1.get first) (L2.get second) L3 L4 L5 hs = true

/-- Thirty-two independently compiled pairs of original coarse roots. -/
noncomputable def windows : List Window :=
  ['''+',\n   '.join(f'⟨⟨{i}, by change {i} < 12; decide⟩, ⟨{j}, by change {j} < 12; decide⟩, ⟨_, Slab{i:02}_{j:02}.checked⟩⟩' for i,j in ids)+''']

/-- Original two-dimensional coordinates in the order of the admitted windows. -/
noncomputable def positions := windows.map (fun w => (w.first, w.second))

/-- Exactly 112 published pairs of phase roots still lie outside this cohort. -/
theorem remaining_count : (((List.finRange L1.length).flatMap (fun i =>
    (List.finRange L2.length).map (fun j => (i,j)))).filter (fun p => !(positions.contains p))).length = 112 := by
  decide +kernel

/-- The exact arithmetic still required by the original finite tree. -/
def Remaining : Prop := ∀ (i : Fin L1.length) (j : Fin L2.length), (i,j) ∉ positions →
  ∃ hs, subL cfg t2cfg HintOwners.hinted (L1.get i) (L2.get j) L3 L4 L5 hs = true

/-- All original coarse windows are covered by the retained proofs and the 112 additional sub-tree decisions. -/
theorem all_checks (rest : Remaining) : HintCover.Checks := by
  intro a ha b hb
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
  by_cases h : (i,j) ∈ positions
  · obtain ⟨v, _, hv⟩ := List.mem_map.mp h
    have hi := congrArg Prod.fst hv
    have hj := congrArg Prod.snd hv
    change v.first = i at hi
    change v.second = j at hj
    rw [← hi, ← hj]
    exact v.checked
  · exact rest i j h

/-- Continuous ray classification at the four published bounds on every real phase vector of a retained window. -/
theorem classified (i : Fin windows.length) (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - (L1.get (windows.get i).first).k/192| ≤ 2^3/192)
    (h2 : |β m2 - (L2.get (windows.get i).second).k/192| ≤ 2^3/192)
    (cube : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    ∃ (u : I6 → ℝ) (a : ℝ), u j0 = 0 ∧ 0 ≤ a ∧ (∀ j, |β j-u j| ≤ a) ∧
      ((∀ δ, Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar δ →
        LeafRej ((1/(2*Real.pi)) • Pmat tab.pq) δ u a) ∨ HintOwners.Labelled u a) := by
  obtain ⟨hs, ok⟩ := (windows.get i).checked
  exact HintCover.closed_sub _ _ (List.get_mem _ _) (List.get_mem _ _) hs ok β h0 h1 h2 cube

#print axioms remaining_count
#print axioms all_checks
#print axioms classified
run_cmd do
  for decl in #[``remaining_count, ``all_checks, ``classified] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.Seed0Native.Cohort32
'''
add('Cohort32',s)
f=(t/'snapshot/joint/MUB6Joint/CertifiedFirstSeed.lean').read_text()
f=f.replace('import MUB6Joint.Seed0Native.Whole','import MUB6Joint.Seed0Native.Cohort32').replace('MUB6Joint.CertifiedFirstSeed','MUB6Joint.Seed0Native.Cohort32.Physical')
f=f.replace('The released first seed, consuming the concrete complete bin tree and physical graph.','First seed from the complete physical graph and the 112 sub-tree decisions remaining after the checked cohort.')
f=f.replace('The first atlas seed with every field instantiated at its published inputs.','The published first seed once the remaining 112 arithmetic checks are supplied.')
f=f.replace('noncomputable def certified :','noncomputable def certified (rest : Remaining) :').replace('theorem excludes {','theorem excludes (rest : Remaining) {')
f=f.replace('Seed0Native.all_checks','(all_checks rest)')
add('Cohort32Physical',f)
build('native-first-32-continuous',p,[ns+'.Cohort32'],10)
build('native-first-112-through-full-physical-graph',p,[ns+'.Cohort32Physical'],10)
