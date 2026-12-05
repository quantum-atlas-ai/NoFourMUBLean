"""Check the genuine 2346 matched chart and consume it under the current lock."""
from hashlib import sha256
import json
from pathlib import Path
import re
from time import sleep

from assemble_actual_sc175_upper_join import put
from continue_proofs_dec03 import build, t
from verify_group00_matched_sc175 import CURRENT, PILOT, modules_from_source, verified

providers = (
    ('group00-2346-sliced-continuation-and-original-atlas','SlicedCertifiedMatched2346'),
    ('group00-2346-separated-coefficient-original-atlas-field','SeparatedCubicMatched2346'),
    ('group00-original-2346-global-atlas-consumer-kernel','CertifiedMatched2346'),
    ('group00-original-2346-rowwise-ball-and-atlas-kernel','RowwiseCertifiedMatched2346'),
    ('group00-original-2346-frobenius-ball-and-atlas-kernel','FrobeniusCertifiedMatched2346'),
    ('group00-original-2346-factored-ball-and-atlas-kernel','FactoredCertifiedMatched2346'),
)

kit = 'MUB6Joint.Mixed.Group00RootCoverage'
white = {'propext','Classical.choice','Quot.sound'}
out_name = 'MUB6Joint.Mixed.Seed2346FromSC175RootChecks'


def evidence(module,theorem):
    relative=Path(*module.split('.'))
    path=CURRENT/relative.with_suffix('.lean')
    obj=CURRENT/'.lake/build/lib/lean'/relative.with_suffix('.olean')
    trace=obj.with_suffix('.trace')
    setup=CURRENT/'.lake/build/ir'/relative.with_suffix('.setup.json')
    log=json.loads(trace.read_bytes())
    assert not log['synthetic'] and any(Path(name)==path for name,_ in log['inputs'])
    joined=' '.join(line['message'] for line in log['log'])
    result=re.search(rf"'{re.escape(theorem)}' depends on axioms:\s*\[([^\]]*)\]",joined)
    assert result and set(re.findall(r'[\w.]+',result[1]))==white, theorem
    digest=lambda p:sha256(p.read_bytes()).hexdigest()
    return {'theorem':theorem,'source_sha256':digest(path),'olean_sha256':digest(obj),
            'trace_sha256':digest(trace),'axioms':sorted(white)},json.loads(setup.read_bytes())['importArts']


def stage(provider):
    source=f"""import {kit}
import {PILOT+provider}
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.SourceTube
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2

/-- Install the matched representative of original seed 2346 with the published SC175 arithmetic. -/
noncomputable def row2346 (roots : RootChecks) : Mixed.SeedBallCert :=
  row_from_roots roots 0 MUB6Joint.PilotBox.{provider}.matched

/-- On the original closed ball, the physical matched chart is excluded by the retained SC175 roots. -/
theorem excludes2346 (roots : RootChecks) {{K : Mat6}} (had : Hadamard6.IsHadamard K)
    (w : Fin 4 → ℝ) (within : wnorm w ≤ ((Pilot.chart 0).entry.2.val.radius : ℝ))
    (matched : MatchedO (Pilot.chart 0).orient
      (seedOf ((fun j => ((Pilot.chart 0).theta j : ℝ)) +
        ((Rat.castHom ℝ).mapMatrix (Pilot.chart 0).frame).mulVec w)) K) :
    ¬ QuartetEdge K :=
  (row2346 roots).excludes ⟨had, w, within, matched⟩

#print axioms row2346
#print axioms excludes2346
run_cmd do
  for decl in #[``row2346, ``excludes2346] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"

end MUB6Joint.MixedFourier.SourceTube
"""
    put(CURRENT/Path(*out_name.split('.')).with_suffix('.lean'),source.encode())


def run():
    while True:
        selected=next((name for gate,name in providers if verified(gate)),None)
        if selected is not None:
            break
        sleep(30)
    provider=PILOT+selected
    modules_from_source(provider)
    build('group00-first-verified-physical-matched-chart-current-lock',CURRENT,[provider],6)
    exact,_=evidence(provider,provider+'.matched')
    while not verified('fourier-global-atlas-original-sc175-root-checked-four'):
        sleep(30)
    stage(selected)
    build('group00-2346-actual-matched-current-sc175-root-checks',CURRENT,[out_name],4)
    report,imports=evidence(out_name,'MUB6Joint.MixedFourier.SourceTube.excludes2346')
    obj,=[CURRENT/path for group in imports[provider] for path in group if path.endswith('.olean')]
    assert sha256(obj.read_bytes()).hexdigest()==exact['olean_sha256']
    report['current_matched_chart']=exact
    (t/'group00-2346-matched-chart-to-sc175-root-checks.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':
    run()
