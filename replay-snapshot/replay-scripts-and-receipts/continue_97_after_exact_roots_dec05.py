"""Use the exact all-root SC175 consumer for the 97 original source slots."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import time

from continue_ordered_fourier_to_atlas import source_inputs, DIRECT
from assemble_actual_sc175_upper_join import NEW, JOINT, put
from continue_proofs_dec03 import build, t
from retain_ordered_fourier_stage import checked_inputs, read_audit

root = Path('MUB6Joint/Mixed')
pending = t/'mub6-current-97-after-original-roots'
initial = 'MUB6Joint.Mixed.FourPlacedFromAllRoots'
all_rows = 'MUB6Joint.Mixed.Direct97FromRoots'
consumer = 'MUB6Joint.Mixed.Direct97Coverage'
group00 = 'MUB6Joint.MixedFourier.SourceTube.four_exclude'
stage_key = 'fourier-four-published-enclosures-via-checked-roots'


def ensure_file(relative, text):
    put(pending/relative,text.encode())


def stage():
    sources, ids = source_inputs()
    for path, data in sources.items():
        put(pending/path,data)
    coordinates = pending/root/'ChartRows'
    subprocess.run([sys.executable,'-B',str(NEW/'pursuits/mub6/experiments/export_fourier_chart_rows.py'),
                    str(coordinates)],cwd=NEW,check=True)
    assert (coordinates/'Group00.lean').read_bytes()==(JOINT/root/'ChartRows/Group00.lean').read_bytes()
    word = 'import MUB6Joint.Mixed.FourPlacedExclusion\n'
    original = DIRECT.read_text()
    assert original.count(word)==1
    ensure_file(root/'Direct97FromRoots.lean', original.replace(word, f'import {initial}\n'))
    text = (t/'FourierCoverage.lean').read_text()
    text = text.replace('import MUB6Joint.Mixed.Fourier97\n',
                        f'import {all_rows}\nimport MUB6Joint.Mixed.AffineCertificate\n')
    text = text.replace('namespace MUB6Joint.MixedFourier.Released','namespace MUB6Joint.MixedFourier.Direct97')
    text = text.replace('end MUB6Joint.MixedFourier.Released','end MUB6Joint.MixedFourier.Direct97')
    start = '/-- Install the real SC175 theorem'
    assert text.count(start)==1
    before = '''/-- The original index in the certified affine enclosure array. -/
private def originalIndex (i : Fin charts.length) : Fin Whole.records.length :=
  ⟨i.val, by simpa only [← same_entries, List.length_map] using i.isLt⟩

private theorem same_row (i : Fin charts.length) :
    (charts.get i).entry = Whole.records.get (originalIndex i) := by
  simp [originalIndex, ← same_entries, List.get_eq_getElem]

/-- The physically verified original SC175 certificate supplies this row's
local exclusion, with its original phase center, frame and radius. -/
theorem excludes_affine (i : Fin charts.length) : (charts.get i).AffineExclusion := by
  change (let s := (charts.get i).entry.2.val
          ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ),
            wnorm w ≤ (s.radius : ℝ) →
            frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ) →
            ¬ QuartetEdge (phaseMat Q))
  rw [same_row]
  exact SourceTube.Complete.all_exclude (originalIndex i)

private noncomputable def installed (i : Fin charts.length) (c1 : (charts.get i).Matched) :
    Mixed.SeedBallCert := (charts.get i).ofAffine (excludes_affine i) c1

private theorem nonnegative (i : Fin charts.length) (c1 : (charts.get i).Matched) :
    0 ≤ (installed i c1).r := by
  change 0 ≤ ((charts.get i).entry.2.val.radius : ℝ)
  have checked := (charts.get i).entry.2.property
  simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact_mod_cast checked.2.1

'''
    text = text.replace(start,before+start)
    text = text.replace('(charts.get i).install sc175 (c1 i)','installed i (c1 i)')
    text = text.replace('(charts.get i).origin_radius sc175 (c1 i)','nonnegative i (c1 i)')
    text = text.replace('``same_entries, ``count, ``rows_at_fourier,``greatest',
                        '``same_entries, ``count, ``excludes_affine, ``rows_at_fourier, ``greatest')
    assert 'sc175 (c1' not in text and 'SourceTube.Complete.all_exclude' in text
    ensure_file(root/'Direct97Coverage.lean',text)
    report = {'original_indices':ids,'sources':{
        str(p.relative_to(pending)):sha256(p.read_bytes()).hexdigest()
        for p in sorted(pending.rglob('*.lean'))}}
    (pending/'source-bindings.json').write_text(json.dumps(report,indent=2)+'\n')
    print('Validated staged enclosures, fits and chart order for',len(ids),'original indices.',flush=True)
    return report


def finished(key):
    mark, log = (t/(key+suffix) for suffix in ('.exit','.log'))
    return mark.is_file() and log.is_file() and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns and mark.read_text().strip()=='0'


def consume(report):
    while not finished(stage_key):
        time.sleep(30)
    verified = read_audit(JOINT,initial,group00)
    for name,digest in report['sources'].items():
        path = Path(name)
        data = (pending/path).read_bytes()
        assert sha256(data).hexdigest()==digest
        put((JOINT if path.parts[0]=='MUB6Joint' else NEW)/path,data)
    package = 'QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube'
    for a in range(1,25,4):
        build(f'fourier-exact-root-fit-batch-{a:02d}',NEW,
              [f'{package}.Group{j:02d}' for j in range(a,min(a+4,25))],8)
    build('fourier-97-local-exclusions-with-the-actual-root-stage',JOINT,[all_rows],8)
    local = read_audit(JOINT,all_rows,'MUB6Joint.MixedFourier.SourceTube.Complete.all_exclude')
    actual = checked_inputs(JOINT,all_rows,[(initial,JOINT)])
    assert actual[initial]==verified['olean_sha256']
    local['actual_imports'] = actual
    build('fourier-97-global-coverage-with-the-actual-root-stage',JOINT,[consumer],8)
    global_result = read_audit(JOINT,consumer,'MUB6Joint.MixedFourier.Direct97.greatest')
    global_result['actual_imports'] = checked_inputs(JOINT,consumer,[(all_rows,JOINT)])
    assert global_result['actual_imports'][all_rows]==local['olean_sha256']
    result = {'original_indices':report['original_indices'],'local':local,'global':global_result,
              'pending_global_fields':['matched representatives','remaining seed rows','edge ball',
                                       'seed and edge boundary covers','Tao exclusion']}
    (t/'fourier-exact-roots-97-local-and-global.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':
    data = stage()
    if '--run' in sys.argv:
        consume(data)
