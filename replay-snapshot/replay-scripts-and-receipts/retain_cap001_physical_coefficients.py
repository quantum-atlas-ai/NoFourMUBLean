"""Retain the checked physical Cap001 coefficients and their actual imports."""
from pathlib import Path
import json
import re

from retain_verified_group00_sources_dec05 import (
    actual, archive, axe, dump, hash_file, notes, repo, source, successful, white, work,
)

extension = 'QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedPhaseError'
modules = {
    'CapPolynomialPhase': ('CapPolynomialPhase', ('evaluate', 'target_difference', 'scaled_eval')),
    'Cap2346Subdiv.RationalAudit': ('Cap2346Subdiv', ('origin_fits','target_inverse','linear_fits','second_fits')),
    'Cap2346Subdiv.Readback': ('Cap2346Subdiv', ('constant_real', 'linear_real', 'second_real')),
    'Cap2346AffineResidual.Coefficients': ('Cap2346AffineResidual', ('constant_fits', 'tangent_fits', 'quadratic_fits')),
    'Cap2346AffineResidual.PhysicalCoefficients': (
        'Cap2346AffineResidual', ('physical_const', 'physical_linear', 'physical_quad')
    ),
    'WeightedGramJets': ('WeightedNormal', ('from_normal_jets',)),
}


def target_of(mod):
    return (archive if mod.startswith('MUB6Joint.') else repo)/source(mod)


def direct_imports(mod):
    return re.findall(r'^(?:public )?import ((?:QatlibOpenQuestions|MUB6Joint)\.[\w.]+)$',
                      (work/source(mod)).read_text(), re.M)


def validate_extension():
    before = (work/source(extension)).read_text()
    after = target_of(extension).read_text()
    add = re.compile(r'/-- The change from the quadratic predictor is exactly the normal-frame correction\. -/\n'
                     r'.*?(?=private theorem chart_split)', re.S)
    match = add.search(after)
    assert match and all(f'theorem {d}' in match[0] for d in ('chart_correction', 'chart_predictor_error'))
    patched, n = add.subn('', after)
    assert n == 1 and patched.split('#print axioms phase_error', 1)[0] == before.split('#print axioms phase_error', 1)[0]
    assert 'sorry' not in match[0] and 'axiom ' not in match[0]


def resolve(mod, copied):
    base = target_of(mod)
    if mod == extension:
        validate_extension()
        return
    if base.exists():
        assert hash_file(work/source(mod)) == hash_file(base), mod
        return
    if base in copied:
        return
    actual(mod, copied)
    for dep in direct_imports(mod):
        resolve(dep, copied)


def main():
    for key in ('group00-2346-exact-affine-error-from-the-physical-coefficients',
                'group00-2346-cap001-rational-coefficients-audit','group00-explicit-weighted-normal-ray-jets'):
        assert successful(key), key
    copied = {}
    report = {}
    for name, (namespace, declarations) in modules.items():
        mod = 'MUB6Joint.PilotBox.' + name
        resolve(mod, copied)
        ev, setup, info = actual(mod, copied)
        audits = axe(ev)
        theorems = {}
        for decl in declarations:
            fq = f'MUB6Joint.PilotBox.{namespace}.{decl}'
            assert set(audits[fq]) <= white, fq
            theorems[fq] = audits[fq]
        imports = {}
        for dep in direct_imports(mod):
            rel = source(dep)
            obj, = [Path(x) for group in setup['importArts'][dep] for x in group if x.endswith('.olean')]
            used = {'source_sha256': hash_file(work/rel), 'imported_olean_sha256': hash_file(obj)}
            if dep == extension:
                used.update({'canonical_source_sha256': hash_file(repo/rel),
                             'canonical_extension': ['chart_correction', 'chart_predictor_error']})
            else:
                dst = target_of(dep)
                assert (dst.read_bytes() if dst.exists() else copied[dst]) == (work/rel).read_bytes(), dep
            imports[dep] = used
        info.update({'axioms': theorems,'actual_imports': imports})
        report[mod] = info
    for path,data in copied.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    cap = notes/'fourier-2346-cap1-lean-coefficient-inputs.json'
    book = json.loads(cap.read_bytes())
    book['lean_proof_replay'] = True
    weighted = 'MUB6Joint.PilotBox.WeightedGramJets'
    audit = 'MUB6Joint.PilotBox.Cap2346Subdiv.RationalAudit'
    book['kernel_original_coefficients']['audit'] = report[audit]
    book['kernel_affine_subtracted_coefficients'] = {
        'scope': 'The coefficients of the physical quadratic predictor minus the original Cap001 affine predictor.',
        'modules': {mod:info for mod,info in report.items() if mod not in (weighted,audit)},
    }
    dump(cap,book)
    normal = notes/'fourier-physical-residual-graph.json'
    graph = json.loads(normal.read_bytes())
    graph['proofs'][weighted] = report[weighted]
    dump(normal,graph)
    print('Archived',len(copied),'source files')


if __name__ == '__main__':
    main()
