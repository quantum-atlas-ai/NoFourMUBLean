"""Consume the all-roots SC175 exclusion at the 97 released atlas indices."""
import json
from pathlib import Path
import time

from assemble_actual_sc175_upper_join import EDGES, GEO, JOINT, NUMBERS, put
from continue_ordered_fourier_to_atlas import run, source_inputs
from continue_proofs_dec03 import done, t
from retain_ordered_fourier_stage import PREFIX, checked_inputs, read_audit

key = 'fourier-four-published-enclosures-via-checked-roots'
module = 'MUB6Joint.Mixed.FourPlacedFromAllRoots'
decl = 'MUB6Joint.MixedFourier.SourceTube.four_exclude'
stage = 'SC175Consumer.StageFromAllRoots'
roots = 'KernelAtlas.SC175Replay.AllRootChecks'
edges = 'KernelAtlas.X.SC175.UpperPairs.Rows.All'
original = 'MUB6Joint.Mixed.FourPlaced'
result = t / 'fourier-four-source-all-roots-exclusions.json'


def verified():
    success, details = (t / (key + suffix) for suffix in ('.exit','.log'))
    return (details.exists() and success.exists() and success.stat().st_mtime_ns >= details.stat().st_mtime_ns
            and success.read_text().strip() == '0')


files, seeds = source_inputs()
while not verified():
    if (t / 'fourier-four-source-upper-exclusions.json').exists() or done('fourier-source-group00-direct-exclusion'):
        raise SystemExit('An earlier route already takes over the 97-chart continuation.')
    time.sleep(30)
four = read_audit(JOINT, module, decl)
four['actual_imports'] = checked_inputs(JOINT, module, [(stage, GEO), (original, JOINT)])
producer = read_audit(GEO, stage, PREFIX + '.UpperPairs.checked_stage')
producer['actual_imports'] = checked_inputs(GEO, stage,
    [(roots, NUMBERS), ('SC175Consumer.CoverFromAuditedParams', GEO), ('SC175Consumer.StageFromCheckedCover', GEO)])
graph = read_audit(EDGES, edges, PREFIX + '.UpperPairs.edges_checked')
tree = read_audit(NUMBERS, roots, PREFIX + '.ReplayRoots.all_roots')
rev, = [pkg['rev'] for pkg in json.loads((JOINT/'lake-manifest.json').read_bytes())['packages'] if pkg['name']=='Qatlib']
assert rev == '93adf0b6c772cbd59b1197a7b3b9135548edb82f'
receipt = {'original_seeds': seeds[:4], 'exclusion': four, 'stage_c': producer, 'arithmetic_phase_roots': tree,
           'ordered_physical_pairs': graph, 'qatlib_revision': rev}
put(result, (json.dumps(receipt, indent=2) + '\n').encode())
run(files, seeds, receipt_path=result, first=module)
