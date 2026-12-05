"""Retain audited second-jet, higher-order tensor and whole-ball conversion results."""
from retain_verified_group00_sources_dec05 import actual, axe, dump, local_imports, notes, successful, white
import json

decls = [
    ('SecondBinding2346', 'group00-genuine-second-predictor-residual-2346-kernel', ['bound']),
    ('PredictorBudget', 'group00-physical-predictor-budget-kernel', ['residual','normal_ray']),
    ('PhysicalTensorGrid', 'group00-exact-cubic-and-quartic-phase-grid-kernel', ['evaluation','cubic','quartic']),
]
copied = {}
path = notes/'fourier-physical-residual-graph.json'
report = json.loads(path.read_bytes())
for short, gate, labels in decls:
    assert successful(gate), gate
    tag = 'MUB6Joint.PilotBox.'+short
    trace, inputs, proof = actual(tag,copied)
    printed = axe(trace)
    audits = {}
    for label in labels:
        name = tag+'.'+label
        if name in printed:
            assert set(printed[name])==white
            audits[name]=printed[name]
        else:
            assert short=='PhysicalTensorGrid' and label in ('evaluation','cubic')
            audit_lean = next(p.read_text() if p.is_file() else b.decode()
                              for p,b in copied.items() if p.stem==short)
            assert 'Lean.collectAxioms' in audit_lean and f'``{label}' in audit_lean
            audits[name]={'upper_bound':sorted(white),'method':'in-module Lean.collectAxioms'}
    proof.update({'axiom_checks':audits,'actual_imports':local_imports(tag,inputs,copied)})
    report['proofs'][tag]=proof

for target, payload in copied.items():
    target.write_bytes(payload)
dump(path,report)
print([module for module,_,_ in decls])
