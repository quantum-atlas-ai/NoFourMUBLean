"""Project the exact physical-edge predicates into the numerical SC175 project."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import shutil
import subprocess
import sys

from continue_proofs_dec03 import build, t

repo = t.parent / 'mub6-fourier-sc175-20261204'
source = t / 'sc175-arithmetic-edge-replay'
out = t / 'sc175-pure-edge-arithmetic'
leaf = Path('KernelAtlas/X/SC175')
src = source / 'kernel_atlas/lean/KernelAtlas'
light = t / 'sc175-light-qa'
seed = t / 'seed0-light-qa'
sys.path.insert(0, str(repo / 'pursuits/mub6/experiments'))
from project_sc175_arithmetic import declarations


def configure(refresh=False):
    if not refresh:
        out.mkdir()
    defs = {}
    bindings = {}
    cap = '\nlocal notation "I6" => Sum (Fin 3) (Fin 3)\n\n'

    def take(file, names):
        values = declarations((src / (file + '.lean')).read_text())
        for name in names.split():
            body = values[name]
            assert name not in defs
            defs[name] = body
            bindings[f'{file}:{name}'] = hashlib.sha256(body.encode()).hexdigest()
        return '\n\n'.join(values[n] for n in names.split())

    replay = out / 'KernelAtlas/SC175Replay'
    replay.mkdir(parents=True, exist_ok=refresh)
    for f in ('Data.lean', 'Numerics.lean'):
        original = light / 'KernelAtlas/SC175Replay' / f
        if not refresh:
            shutil.copy2(original, replay / f)
        assert original.read_bytes() == (src / 'SC175Replay' / f).read_bytes()
        assert original.read_bytes() == (replay / f).read_bytes()
    support = take('Bins','m1 m2 m3 m4 m5 sumAcc ParQ') + '\n\n'
    support += take('Tangent','TParQ') + '\n\n' + take('Tangent2K','zv') + '\n\n'
    support += take('Tables','rdiv gmul allNat allI6 Tab Tab.eu Tab.ep Tab.pq colB nodeB') + '\n\n'
    table = (src / 'Tables.lean').read_text()
    lemma = table[table.index('lemma allNat_spec'):table.index('def allI6')]
    bindings['Tables:allNat_spec'] = hashlib.sha256(lemma.strip().encode()).hexdigest()
    support += lemma.replace('lemma allNat_spec', 'theorem allNat_spec', 1)
    support += take('EdgeCheckData','dIdx gadd zsum znorm2 edgeC edgeOB edgeUB labD')
    heading = '''import KernelAtlas.SC175Replay.Numerics
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option warningAsError true
'''
    (replay / 'EdgeBase.lean').write_text(heading + cap + 'namespace NoFourMUBs.KernelAtlas\n\n'
                                          + 'noncomputable section\n\n' + support
                                          + '\n\nend\nend NoFourMUBs.KernelAtlas\n')
    joint = (src / 'Joint2K.lean').read_text()
    joint = joint[joint.index('namespace NoFourMUBs.KernelAtlas'):]
    (out / 'KernelAtlas/Joint2K.lean').write_text(
        'import KernelAtlas.SC175Replay.EdgeBase\n'
        '\nopen scoped BigOperators\n'
        '\nset_option autoImplicit false\n'
        'set_option warningAsError true\n'
        '\nnoncomputable section\n' + cap + joint + '\nend\n'
    )
    out_slabs = out / leaf
    out_slabs.mkdir(parents=True, exist_ok=refresh)
    for f in ('RowValues.lean','SparseEdgeChecks.lean'):
        path = src / 'X/SC175' / f
        text = path.read_text()
        if f == 'SparseEdgeChecks.lean':
            text = text.replace('import KernelAtlas.X.SC175.L2Data\n', 'import KernelAtlas.SC175Replay.EdgeTables\n')
        (out_slabs/f).write_text(text)
    out_probe = out_slabs / 'PhysicalRows/Pair0297.lean'
    data_head = '''import KernelAtlas.SC175Replay.EdgeBase
import KernelAtlas.SC175Replay.Data

set_option autoImplicit false

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas

'''
    tables = take('X/SC175/Data','pq tab') + '\n\n' + take('X/SC175/T2Data','tq2')
    (replay/'EdgeTables.lean').write_text(data_head + tables + '\n\nend NoFourMUBs.KernelAtlas.X.SC175\n')
    if not refresh:
        shutil.copytree(src/'X/SC175/PhysicalRows', out_slabs/'PhysicalRows')
        config = (seed/'lakefile.toml').read_text().replace('Mub6FirstTreeArithmetic','Mub6Sc175EdgesArithmetic')
        config = config.replace('name = "MUB6Joint"','name = "MUB6Unused"')
        (out/'lakefile.toml').write_text(config.split('\n[[lean_lib]]\nname = "MUB6Unused"')[0])
        manifest = json.loads((seed/'lake-manifest.json').read_bytes())
        manifest['name'] = 'Mub6Sc175EdgesArithmetic'
        (out/'lake-manifest.json').write_text(json.dumps(manifest, indent=2)+'\n')
        shutil.copyfile(seed/'lean-toolchain', out/'lean-toolchain')
        pool_dir = out/'.lake/packages'; pool_dir.mkdir(parents=True)

        def clone(spec):
            name, rev, url = (spec[k] for k in ('name','rev','url'))
            orig=seed/'.lake/packages'/name; dest=pool_dir/name
            subprocess.run(['git','clone','--local','--quiet','--no-checkout',orig,dest],check=True)
            subprocess.run(['git','-C',dest,'remote','set-url','origin',url],check=True)
            subprocess.run(['git','-C',dest,'checkout','--quiet','--detach',rev],check=True)
        with ThreadPoolExecutor(max_workers=3) as workers:
            list(workers.map(clone, manifest['packages']))
    probe = (src/'X/SC175/PhysicalRows/Pair0297.lean').read_text()
    probe = probe.replace('import KernelAtlas.X.SC175.SparseEdgeChecks\n',
                          'import KernelAtlas.X.SC175.SparseEdgeChecks\n'
                          'import Lean.Util.CollectAxioms\n')
    audit = '''/-- Neither mask nor the direct tests account for the exclusion of this pair. -/
theorem pair_has_no_direct :
    let a := labs2.getD 0 labD
    let b := labs2.getD 297 labD
    (oR2 0).testBit 297 = false ∧ (uR2 0).testBit 297 = false ∧
      edgeOB tab pq a b = false ∧ edgeUB tab pq a b = false := by
  decide +kernel

/-- Both published nonzero multipliers pass their respective joint tests. -/
theorem pair_uses_joint :
    let a := labs2.getD 0 labD
    let b := labs2.getD 297 labD
    orth 297 ≠ 0 ∧ unbiased 297 ≠ 0 ∧
      jointOB tab cfg pq t2cfg tq2 a b (orth 297) = true ∧
      jointUB tab cfg pq t2cfg tq2 a b (unbiased 297) = true := by
  decide +kernel

#print axioms pair_0_297
#print axioms pair_has_no_direct
#print axioms pair_uses_joint
run_cmd do
  for decl in #[``pair_0_297, ``pair_has_no_direct, ``pair_uses_joint] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
'''
    assert probe.count('#print axioms pair_0_297\n') == 1
    out_probe.write_text(probe.replace('#print axioms pair_0_297\n', audit))
    bindings['Joint2K:full numerical section'] = hashlib.sha256(joint.encode()).hexdigest()
    (out/'edge-input-binding.json').write_text(json.dumps(bindings,sort_keys=True,indent=2)+'\n')
    print(len(bindings), 'exact published declaration or section bindings', flush=True)

if __name__ == '__main__':
    if '--configure' in sys.argv:
        configure()
    if '--refresh' in sys.argv:
        configure(refresh=True)
    if '--check' in sys.argv:
        build('sc175-pure-first-joint-pair', out, ['KernelAtlas.X.SC175.PhysicalRows.Pair0297'], 4)
        build('sc175-pure-full-first-physical-row', out, ['KernelAtlas.X.SC175.PhysicalRows.Row000'], 4)
