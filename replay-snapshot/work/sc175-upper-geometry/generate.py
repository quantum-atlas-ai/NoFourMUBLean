"""Reuse physical edge symmetry in the published continuous Stage C construction."""
from pathlib import Path
import hashlib, json, re, sys, time
from continue_proofs_dec03 import w,q,t,build,done

release = t/'sc175-factored-release'
source = Path(__file__).resolve().parent
native = q/'.lake/mub6-upstream'
area = Path('kernel_atlas/lean/KernelAtlas/X/SC175/UpperPairs')
ns = 'NoFourMUBs.KernelAtlas.X.SC175.UpperPairs'
lib = 'KernelAtlas.X.SC175.UpperPairs.'
def install(f, dest):
    dest.parent.mkdir(exist_ok=True,parents=True)
    if dest.is_file(): assert dest.read_bytes()==f.read_bytes(),dest
    else: dest.write_bytes(f.read_bytes())
def audit(name):
    return f"""#print axioms {name}
run_cmd do
  for ax in ← Lean.collectAxioms ``{name} do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
"""
def emit(name,imports,body):
    out = '\n'.join('import '+x for x in imports)+f"""

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

"""+body.strip()+f'\nend {ns}\n'
    (source/(name+'.lean')).write_text(out)
emit('Decision',['KernelAtlas.Joint2K'],'''
/-- Each retained bit is looked up in both directions. Each excluded pair uses one physical ordering. -/
noncomputable def decision (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ)
    (labs : List Lab) (oR uR : Nat → Nat) (i j o u : Nat) : Bool :=
  let a := labs.getD i labD
  let b := labs.getD j labD
  (((oR i).testBit j && (oR j).testBit i) || edgeOB tb pq a b || jointOB tb c pq t tq a b o) &&
  (((uR i).testBit j && (uR j).testBit i) || edgeUB tb pq a b || jointUB tb c pq t tq a b u)
''')
template = (release/'kernel_atlas/lean/KernelAtlas/StageCK2B.lean').read_text()
defn = template[template.index('noncomputable def stageCK2B'):template.index('\nend NoFourMUBs.KernelAtlas')].strip()
defn = defn.replace('stageCK2B','stage_from_ordered').replace(' {HO HU : List (List ℕ)}','')
old = '(hed : edgesOK2 tb c pq t tq labs oR uR HO HU = true)'
assert defn.count(old)==1
defn=defn.replace(old,'''(hed : ∀ b d : Fin labs.length, b ≤ d → ∃ o u : Nat,
        decision tb c pq t tq labs oR uR b d o u = true)''')
lo = defn.index('  { ι :=')
defn = defn[:lo]+'''  have pairs (δ : RMat6) (hδ : Admissible (Tmat t.tc tq) rH n r rF δ)
      (b d : Fin labs.length) :
      ((oR b).testBit d = true ∨ EdgeOExcl ((1/(2*Real.pi)) • Pmat tb.pq) δ
        (labs.get b).v (labs.get b).s (labs.get d).v (labs.get d).s) ∧
      ((uR b).testBit d = true ∨ EdgeUExcl ((1/(2*Real.pi)) • Pmat tb.pq) δ
        (labs.get b).v (labs.get b).s (labs.get d).v (labs.get d).s) := by
    apply OrderedPairs.directions (v := fun i : Fin labs.length => (labs.get i).v)
      (s := fun i => (labs.get i).s) (O := fun i j => (oR i).testBit j = true)
      (U := fun i j => (uR i).testBit j = true)
    intro i j hij
    obtain ⟨o,u,ok⟩ := hed i j hij
    simp only [decision, Bool.and_eq_true, Bool.or_eq_true, getD_fin] at ok
    constructor
    · rcases ok.1 with (keep | direct) | joint
      · exact Or.inl keep
      · exact Or.inr (edgeOB_sound hp hEU (labsOK_spec hok (List.get_mem _ _)) direct _ δ)
      · exact Or.inr (jointOB_sound hp ht htab (labsOK_spec hok (List.get_mem _ _)) joint
          hK0 hK hKb hr hrF hrH hn δ hδ)
    · rcases ok.2 with (keep | direct) | joint
      · exact Or.inl keep
      · exact Or.inr (edgeUB_sound hp hEU (labsOK_spec hok (List.get_mem _ _)) direct _ δ)
      · exact Or.inr (jointUB_sound hp ht htab (labsOK_spec hok (List.get_mem _ _)) joint
          hK0 hK hKb hr hrF hrH hn δ hδ)
'''+defn[lo:]
a,b=defn.index('    hO := '),defn.index('    hgraph := ')
defn = defn[:a]+'''    hO := fun b d miss δ hδ => ((pairs δ hδ b d).1).resolve_left miss
    hU := fun b d miss δ hδ => ((pairs δ hδ b d).2).resolve_left miss
'''+defn[b:]
emit('Stage',[lib+'PairSymmetry',lib+'Decision','KernelAtlas.Joint2S'],defn+'\n\n'+audit('stage_from_ordered'))
tables=[]
for key in ('HOr','HUr'):
    f=t/'sc175-pair-hints'/(key+'.json')
    assert hashlib.sha256(f.read_bytes()).hexdigest()==json.loads((f.parent/'source.json').read_bytes())['tables'][key]['sparse_sha256']
    tables.append([dict(r) for r in json.loads(f.read_bytes())])
assert len(tables[0])==len(tables[1])==408
body=[]
for i in range(400,408):
 for j in range(i,408):
    o,u=[r[i].get(j,0) for r in tables]
    body.append(f"""theorem p{i}_{j} : decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 {i} {j} 0x{o:x} 0x{u:x} = true := by decide +kernel""")
assert len(body)==36
# Separate each source row to bound per-process kernel reduction.
for i in range(400,408):
    name='Tail'+str(i)
    emit(name,[lib+'Decision','KernelAtlas.X.SC175.Rows2','Lean.Util.CollectAxioms'],
         '\n\n'.join(s for s in body if s.startswith('theorem p'+str(i)+'_'))+'\n\n'+audit('p'+str(i)+'_'+str(i)))
install(source/'PairSymmetry.lean',native/area/'PairSymmetry.lean')
for f in source.glob('*.lean'): install(f,release/area/f.name)
if __name__=='__main__':
    print('Prepared 36 ordered source pairs, including 2 orthogonal joint multipliers and 5 unbiased joint multipliers.',flush=True)
    while not any('Running as unit: qatlib-lean-build-' in (t/(n+'.log')).read_text()
                  for n in ['factored-release-physics','shared-slab-geometry','four-original-sc175-continuous']):time.sleep(10)
    build('sc175-physical-reverse-labels',native,[lib+'PairSymmetry'],10)
    while not done('factored-release-physics'):time.sleep(30)
    build('sc175-physical-ordered-stage',release,[lib+'Stage'],6)
    for i in range(407,399,-1):build('sc175-physical-ordered-tail-'+str(i),release,[lib+'Tail'+str(i)],6)
