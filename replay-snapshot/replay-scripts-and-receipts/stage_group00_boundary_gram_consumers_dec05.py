"""Bind the checked nonlinear Gram estimates to their original spherical-cap records."""
import json
from hashlib import sha256
from pathlib import Path
import re
import time

from continue_proofs_dec03 import build, t

project = t/'group00-geometry-qa'
repo = t.parent/'mub6-fourier-sc175-20261204'
gram = 'QatlibOpenQuestions.OpenQuestions.MUB6.Group00CornerBounds'
polar = 'QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch'
helper = 'MUB6Joint.PilotBox.CapGramInput'
prefix = 'MUB6Joint.PilotBox.BoundaryGram'
seeds = (2346, 2569, 2598, 2634)
allowed = {'Classical.choice','Quot.sound','propext'}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def source(module):
    return Path(*module.split('.')).with_suffix('.lean')


def write(module,text):
    path = project/source(module)
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():
        assert path.read_text()==text, path
    else:
        path.write_text(text)


def cap_source(row, gram_seed):
    idx = row['cap']
    name = f'Cap{idx:03}'
    decls = [f"""namespace {name}

/-- The published cap in the original array. -/
def cap : Cap := caps {idx}

private theorem den_pos : 0 < cap.den := by decide +kernel
"""]
    accepted = set()
    for kind, bound in row['rational_grams'].items():
        family = kind.capitalize()
        dim = len(bound['predictor'])
        decls.append(f"""namespace {family}
open {gram_seed}.{name}.{family}

private theorem normal_eq :
    normal = ![(cap.a : ℚ), (cap.b : ℚ), (cap.c : ℚ), (cap.d : ℚ), -(cap.num : ℚ) / cap.den] := by
  funext j
  fin_cases j <;> decide +kernel

/-- A point in the original boundary cap satisfies the checked target norm
whenever its true normalized output meets the published predictor budget. -/
theorem norm_lt_one {{r : ℝ}} (hr : 0 < r) {{w : Fin 4 → ℝ}}
    (sphere : ∑ i, (w i)^2 = r^2) (hit : cap.Hits r w)
    (actual : Fin {dim} → ℝ)
    (residual : let z : Fin 5 → ℝ := Fin.snoc (fun i : Fin 4 => w i / r) 1
      ∑ j, (actual j - ∑ i, (predictor j i : ℝ) * z i)^2 < (budget : ℝ)^2) :
    ∑ j, (actual j)^2 < 1 :=
  CapGramInput.inside cap normal normal_eq predictor budget (by decide +kernel) perturbed_inside
    hr den_pos sphere hit actual residual

#print axioms norm_lt_one
run_cmd do
  for ax in ← Lean.collectAxioms ``norm_lt_one do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

end {family}
""")
        accepted.add(f'{name}.{family}.norm_lt_one')
    return '\n'.join(decls)+f'\nend {name}\n',accepted


def stage():
    reports = {}
    accepted_grams = read(repo/'pursuits/mub6/notes/fourier-group00-corner-gram-kernel.json')['verified_seeds']
    for seed in seeds:
        package = f'{prefix}.Seed{seed}'
        gram_seed = f'{gram}.Seed{seed}'
        tables = f'{polar}.Seed{seed}.Tables'
        replay = t/'group00-original-corner-bounds'/f'Seed{seed}.json'
        evidence = accepted_grams[str(seed)]
        assert digest(replay)==evidence['replay_input_sha256']
        published = read(replay)
        rows = [row for row in published['records'] if row['kind']!='T0']
        assert len(rows)==published['rational_gram_caps']
        caps_path=source(tables)
        assert digest(project/caps_path)==digest(repo/caps_path)
        accepted = {}
        for start in range(0,len(rows),4):
            part = f'Part{start//4:02}'
            gram_input = f'{gram_seed}.{part}'
            gram_path=source(gram_input)
            verified_input = evidence['actual_imports'][part]
            assert digest(project/gram_path)==verified_input['source_sha256']
            if (repo/gram_path).exists():
                assert digest(repo/gram_path)==verified_input['source_sha256']
            header = f"""import {helper}
import {gram_input}
import {tables}
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 30000

namespace {package}
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed{seed}

"""
            decls = []
            names = set()
            for row in rows[start:start+4]:
                text, expected = cap_source(row, gram_seed)
                decls.append(text)
                names.update(f'{package}.{x}' for x in expected)
            module = f'{package}.{part}'
            write(module,header+'\n'.join(decls)+f'\nend {package}\n')
            accepted[module]={'declarations':sorted(names),'imports':(helper,gram_input,tables), 'gram_object':verified_input['imported_olean_sha256']}
        root = f'{package}.All'
        write(root, ''.join(f'import {mod}\n' for mod in accepted))
        reports[root]=accepted
    return reports


def audited(module, expected, imports):
    relative=source(module)
    artifact=project/'.lake/build/lib/lean'/relative.with_suffix('.olean')
    trace=artifact.with_suffix('.trace')
    event=read(trace)
    current=project/relative
    assert not event['synthetic'] and any(Path(path)==current for path,_ in event['inputs'])
    log='\n'.join(m['message'] for m in event['log'])
    found={n : set(re.findall(r'[\w.]+',axs)) for n,axs in
           re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]",log)}
    assert set(expected)==set(found) and all(v==allowed for v in found.values()), module
    setup=read(project/'.lake/build/ir'/relative.with_suffix('.setup.json'))['importArts']
    bindings={}
    for dep in imports:
        obj,=[project/name for group in setup[dep] for name in group if name.endswith('.olean')]
        expected_object=project/'.lake/build/lib/lean'/source(dep).with_suffix('.olean')
        assert digest(obj)==digest(expected_object),dep
        bindings[dep]={'source_sha256':digest(project/source(dep)),'olean_sha256':digest(obj)}
    return {'source_sha256':digest(current),'olean_sha256':digest(artifact),'trace_sha256':digest(trace),
            'declarations':sorted(found),'axioms':sorted(allowed),'imports':bindings}


def main(run):
    staged = stage()
    assert sum(len(part['declarations']) for block in staged.values() for part in block.values())==168
    if not run:
        return
    key='group00-rational-gram-nonlinear-cap-targets'
    mark,log = (t/(key+suffix) for suffix in ('.exit','.log'))
    while not (mark.is_file() and log.is_file() and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns):
        time.sleep(20)
    assert mark.read_text().strip()=='0', log
    first = next(iter(next(iter(staged.values()))))
    build('group00-bind-original-first-gram-cap-shard',project,[first],3)
    for root, parts in staged.items():
        seed = root.split('.')[-2].removeprefix('Seed')
        build(f'group00-bind-original-gram-caps-{seed}',project,[root],4)
        evidence = {}
        for mod, entry in parts.items():
            record = audited(mod,entry['declarations'],entry['imports'])
            assert record['imports'][entry['imports'][1]]['olean_sha256']==entry['gram_object'], mod
            evidence[mod]=record
        print(seed,sum(len(x['declarations']) for x in evidence.values()),flush=True)
        (t/f'group00-original-cap-gram-inputs-{seed}.json').write_text(json.dumps(evidence,indent=2)+'\n')


if __name__=='__main__':
    from sys import argv
    main('--run' in argv[1:])
