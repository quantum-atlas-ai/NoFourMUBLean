"""Split only the reduction of the original 21 by 84 mixed projection equations."""

from pathlib import Path
from hashlib import sha256
import json

from assemble_actual_sc175_upper_join import put
from continue_proofs_dec03 import t


qa = t/'group00-geometry-qa'
base = Path('MUB6Joint/PilotBox')
old = 'SplitMixedProjectionLiteral2346'
shared = old+'ColumnsData'
group = old+'Columns'
prefix = 'MUB6Joint.PilotBox.'
namespace = prefix+old
setup = '''set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 32000
'''
header = '''import {data}
{extra}

{settings}
namespace {namespace}

'''
size = 12
chunks = 7
rows = 21


def stage():
    parent = t/'group00-mixed-projection-by-columns'
    assert size*chunks==84
    previous = parent/'unsplit-reduction.lean'
    if not previous.exists():
        previous = qa/base/(old+'.lean')
    original_digests = {
        old+'.lean':sha256(previous.read_bytes()).hexdigest(),
        old+'Data.lean':sha256((qa/base/(old+'Data.lean')).read_bytes()).hexdigest(),
    }
    files = {}
    files[base/(shared+'.lean')] = header.format(
        data=prefix+old+'Data',extra='import Lean.Elab.Tactic.Omega',settings=setup,namespace=namespace
    ) + '''
private instance (i : Fin 21) (j : Fin 84) : Decidable (Matches i j) := by
  unfold Matches
  infer_instance

/-- The original column in one of the seven equal checked slices. -/
def column (g : Fin 7) (j : Fin 12) : Fin 84 :=
  ⟨12 * g.val + j.val, by have hg := g.isLt; have hj := j.isLt; omega⟩

/-- Exact reduction on one output row and twelve original projection columns. -/
def SliceOK (i : Fin 21) (g : Fin 7) : Bool :=
  (List.ofFn fun j : Fin 12 => j).all fun j => decide (Matches i (column g j))

/-- A successfully checked slice supplies the corresponding original entry equality. -/
theorem checked_at {i : Fin 21} {g : Fin 7} (h : SliceOK i g = true) (j : Fin 12) :
    Matches i (column g j) := by
  exact of_decide_eq_true ((List.all_eq_true.mp h) j (List.mem_ofFn.mpr ⟨j, rfl⟩))

end MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346
'''
    imports = []
    use = []
    for i in range(rows):
        suffix = f'Row{i:02d}'
        imports.append(f'import {prefix}{group}.{suffix}')
        use.append(f'{suffix}.checked g')
        module = header.format(data=prefix+shared,extra='',
                               settings=setup,namespace=namespace+'.'+suffix).replace('\n\n\n','\n\n',1)
        for j in range(chunks):
            module += f'private theorem block{j} : SliceOK {i} {j} = true := by decide +kernel\n'
        module += (
            f'\n/-- The seven checked slices cover every original entry in output row {i}. -/\n'
            f'theorem checked : ∀ g : Fin 7, SliceOK {i} g = true := by\n'
            + '  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]\n'
            + '  exact ⟨'+', '.join(f'block{j}' for j in range(chunks))+', True.intro⟩\n' 
            +f'\nend {namespace}.{suffix}\n')
        files[base/group/(suffix+'.lean')] = module
    gate = (
        '\n'.join(imports)+'''
import Lean.Util.CollectAxioms

'''+setup+f'\nnamespace {namespace}\n\n'
        +'''private theorem allSlices (g : Fin 7) : ∀ i : Fin 21, SliceOK i g = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨'''+',\n    '.join(', '.join(use[j:j+3]) for j in range(0,len(use),3))+''', True.intro⟩

/-- The original projected mixed interval has the exact released center and width in every entry. -/
theorem checked (i : Fin 21) (j : Fin 84) : Matches i j := by
  have hj := j.isLt
  let g : Fin 7 := ⟨j.val / 12, by omega⟩
  let s : Fin 12 := ⟨j.val % 12, Nat.mod_lt _ (by decide)⟩
  have equal : column g s = j := by
    apply Fin.ext
    exact Nat.div_add_mod j.val 12
  rw [← equal]
  exact checked_at (allSlices g i) s

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

'''+f'end {namespace}\n')
    files[base/(old+'.lean')] = gate
    digests = {}
    for path, source in files.items():
        payload=source.encode()
        put(parent/path,payload)
        digests[path.as_posix()] = sha256(payload).hexdigest()
    data={'source_before':original_digests,'sources':digests,'entries':rows*chunks*size}
    put(parent/'inputs.json',(json.dumps(data,indent=2)+'\n').encode())
    return parent,data


def install(parent,data):
    root=base/(old+'.lean')
    old_source=(qa/root).read_bytes()
    if sha256(old_source).hexdigest() != data['sources'][root.as_posix()]:
        assert sha256(old_source).hexdigest()==data['source_before'][root.name]
        put(parent/'unsplit-reduction.lean',old_source)
    for name,digest in data['sources'].items():
        path=Path(name)
        body=(parent/path).read_bytes()
        assert sha256(body).hexdigest()==digest
        if path == root:
            if (qa/path).read_bytes()!=body:
                (qa/path).write_bytes(body)
        else:
            put(qa/path,body)


if __name__ == '__main__':
    from sys import argv
    directory,witness=stage()
    if '--install' in argv:
        install(directory,witness)
    print(witness['entries'],'exact input pairs preserve both original interval endpoints.')
