"""Assemble the released 408-row graph with the actual physical multipliers chosen separately at each row."""
from pathlib import Path
import hashlib,json,shutil,sys,time
from continue_proofs_dec03 import t,build
n=t/'sc175-factored-release';rel=Path('kernel_atlas/lean/KernelAtlas/X/SC175/PairReplay');src=t/'sc175-sparse-physical-table';src.mkdir(exist_ok=True)
ns='NoFourMUBs.KernelAtlas.X.SC175.PairReplay';root='KernelAtlas.X.SC175.PairReplay.'
original=t/'sc175-pair-hints';report=json.loads((original/'source.json').read_bytes());tables=[]
for k in ['HOr','HUr']:
 f=original/(k+'.json');rows=json.loads(f.read_bytes());assert len(rows)==408
 assert all(r==sorted(r) and len({j for j,v in r})==len(r) and all(0<=j<408 and v>0 for j,v in r) for r in rows)
 assert sum(map(len,rows))==report['tables'][k]['nonzero']
 assert hashlib.sha256(f.read_bytes()).hexdigest()==report['tables'][k]['sparse_sha256']
 tables.append(rows)
def emit(name,imports,body):
 f=src/(name+'.lean')
 out='\n'.join('import '+m for m in imports)+'\n\nset_option autoImplicit false\nset_option warningAsError true\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace '+ns+'\nopen NoFourMUBs.KernelAtlas\n\n'+body.strip()+'\n\nend '+ns+'\n'
 f.write_text(out)
def audit(v):
 return '#print axioms '+v+'\nrun_cmd do\n  for ax in ← Lean.collectAxioms '+chr(96)*2+v+' do\n    unless #[\x60\x60propext, \x60\x60Classical.choice, \x60\x60Quot.sound].contains ax do throwError "unexpected axiom {ax}"'
def pick(r):
 if not r:return '0'
 if len(r)==1:
  j,h=r[0];return f'(if j = {j} then 0x{h:x} else 0)'
 mid=len(r)//2
 return f'(if j < {r[mid][0]} then {pick(r[:mid])} else {pick(r[mid:])})'
emit('PhysicalSpan',[root+'SparseRows','KernelAtlas.X.SC175.L2Data','KernelAtlas.X.SC175.RowValues'],'''
/-- The actual two removed-edge checks specialized to one source label. -/
noncomputable def tests (i : Nat) (o u : Nat → Nat) (j : Nat) : Bool :=
  ((oR2 i).testBit j || edgeOB tab pq (labs2.getD i labD) (labs2.getD j labD) ||
    jointOB tab cfg pq t2cfg tq2 (labs2.getD i labD) (labs2.getD j labD) (o j)) &&
  ((uR2 i).testBit j || edgeUB tab pq (labs2.getD i labD) (labs2.getD j labD) ||
    jointUB tab cfg pq t2cfg tq2 (labs2.getD i labD) (labs2.getD j labD) (u j))

/-- The two physical multipliers for every neighbor of the actual labeled row. -/
structure PhysicalRow (i : Nat) where
  o : Nat → Nat
  u : Nat → Nat
  valid : allNat 408 (tests i o u) = true

abbrev Span (lo hi : Nat) : Prop := ∀ i, lo ≤ i → i < hi → Nonempty (PhysicalRow i)

theorem singleton {i : Nat} (r : PhysicalRow i) : Span i (i+1) := by
  intro j lo hi
  have eq : j = i := by omega
  subst j
  exact ⟨r⟩

theorem union {lo mid hi : Nat} (x : Span lo mid) (y : Span mid hi) : Span lo hi := by
  intro i lb ub
  by_cases before : i < mid
  · exact x i lb before
  · exact y i (by omega) ub
''')
# The first already-targeted row uses its native proof without recomputing its 408 decisions.
emit('Source000',[root+'PhysicalSpan',root+'Row000'],'theorem span000 : Span 0 1 := singleton ⟨hintO0, hintU0, physical_row0⟩\n')
blocks=[(a,min(16,408-a)) for a in range(0,408,16)]
def windowproof():
 return ('  apply allNat_of_ranges ['+', '.join(f'({lo}, {sz})' for lo,sz in blocks)+'] (by decide +kernel)\n'
         '  intro p hp\n  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp\n  rcases hp with '
         +' | '.join('rfl' for _ in blocks)+'\n  exacts ['+', '.join(f'window{lo}' for lo,_ in blocks)+']\n')
for i in range(1,408):
 tag=f'{i:03}';scope='Source'+tag
 body='namespace '+scope+'\n\n'
 for k,rows in zip(['o','u'],tables):body+=f'private def {k} (j : Nat) : Nat :=\n  {pick(rows[i])}\n\n'
 for lo,sz in blocks:
  body+=f'private theorem window{lo} : allNat {sz} (fun k => tests {i} o u ({lo} + k)) = true := by decide +kernel\n\n'
 body+=f'private theorem all_pairs : allNat 408 (tests {i} o u) = true := by\n'+windowproof()+'\nend '+scope+'\n\n'
 # Export the existential row on its original number, preserving private certificates inside the namespace.
 private_end='\nend '+scope+'\n\n'
 body=body.replace(private_end,f'\ntheorem checked : Span {i} {i+1} := singleton ⟨o, u, all_pairs⟩\n'+private_end)
 body+=f'theorem span{tag} : Span {i} {i+1} := {scope}.checked\n\n'+audit('span'+tag)
 emit(scope,[root+'PhysicalSpan'],body)
def joined(exprs):
 if len(exprs)==1:return exprs[0]
 m=len(exprs)//2;return '(union '+joined(exprs[:m])+' '+joined(exprs[m:])+')'
groups=[]
for lo in range(0,408,24):
 hi=min(lo+24,408);tag=f'Layer{lo:03}';groups.append((lo,tag))
 emit(tag,[root+f'Source{i:03}' for i in range(lo,hi)],f'theorem block{lo} : Span {lo} {hi} :=\n  '+joined([f'span{i:03}' for i in range(lo,hi)]))
body='theorem all_labels : Span 0 408 :=\n  '+joined(['block'+str(i) for i,_ in groups])+'''

/-- There exist ordinary finite hint tables whose exact physical edge tests hold on all 408 original rows. -/
theorem physical_tables : ∃ HO HU : List (List Nat), edgesOK2 tab cfg pq t2cfg tq2 labs2 oR2 uR2 HO HU = true := by
  classical
  have len : labs2.length = 408 := by decide +kernel
  let row (i : Nat) (h : i < 408) := Classical.choice (all_labels i (Nat.zero_le _) h)
  let o (i : Nat) := if h : i < 408 then (row i h).o else fun _ => 0
  let u (i : Nat) := if h : i < 408 then (row i h).u else fun _ => 0
  refine ⟨_, _, checked_edges o u ?_⟩
  intro i hi
  rw [len] at hi ⊢
  simpa only [o,u,dif_pos hi,tests] using (row i hi).valid

'''+audit('physical_tables')
emit('PhysicalTables',[root+g for _,g in groups],body)
up=n/'kernel_atlas/lean/KernelAtlas/X/SC175/StageC2.lean';s=up.read_text();a=s.index('theorem edgesOK2_');b=s.index('set_option maxHeartbeats',a);s=s[:a]+s[b:]
s=s.replace('import KernelAtlas.X.SC175.Graph2','import KernelAtlas.X.SC175.ColorCertificate.Released\nimport KernelAtlas.X.SC175.PairReplay.PhysicalTables');s=s.replace('noncomputable def stageC2 {','noncomputable def stageC2Sparse {')
a=s.index('  stageCK2B (tb := tab)');s=s[:a]+'''  let HO := Classical.choose PairReplay.physical_tables
  let rest := Classical.choose_spec PairReplay.physical_tables
  let HU := Classical.choose rest
  have small : labsSmall labs2 = true := by decide +kernel
  stageCK2B (tb := tab)'''+s[a+len('  stageCK2B (tb := tab)'):]
s=s.replace('labs2OK labsSmall2 edgesOK2_\n    cliqueOK2','labs2OK small (Classical.choose_spec rest)\n    ColorCertificate.noTwoReleased')
(src/'SparseStageC.lean').write_text(s)
print('Prepared 408 original rows, both labeled graph tests, 17 ranges, and the continuous Stage C consumer.',flush=True)
# Calibration uses the original row and both genuinely nonzero multipliers before the full row family is admitted.
flag=t/'sc175-physical-edge-row0.exit'
while not flag.exists():time.sleep(25)
if flag.read_text().strip()!='0':sys.exit('original first physical row needs repair')
dest=n/rel;dest.mkdir(parents=True,exist_ok=True)
for f in src.glob('*.lean'):
 d=dest/f.name if f.name!='SparseStageC.lean' else dest.parent/f.name
 if d.exists():assert d.read_bytes()==f.read_bytes(),d
 else:shutil.copy2(f,d)
build('physical-sc175-pairs-first-source-rows',n,[root+'Source000',root+'Source001'])
for lo,tag in groups:build('physical-sc175-pairs-'+tag,n,[root+tag])
build('physical-sc175-pairs-all-labels',n,[root+'PhysicalTables'])
build('physical-sc175-sparse-stageC',n,['KernelAtlas.X.SC175.SparseStageC'])
