"""Bind the first original T0 caps to their exact positions in the 97-row atlas."""
from collections import defaultdict
from hashlib import sha256
import gzip
import json
from pathlib import Path
import re
import time

from assemble_actual_sc175_upper_join import JOINT, NEW, put
from continue_97_after_exact_roots_dec05 import finished, pending
from continue_proofs_dec03 import build, t
from retain_ordered_fourier_stage import read_audit

arena = 'NoFourMUBs.SeedAtlas'
scope = 'MUB6Joint.MixedFourier.Checked97'
q = 'QatlibOpenQuestions.OpenQuestions.MUB6'
local = 'MUB6Joint.Mixed'
raw_file = NEW/'pursuits/mub6/sources/no-four-mubs/seed_atlas_certificate.json.gz'
raw_digest = '33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf'
mixed = JOINT/'MUB6Joint/Mixed'


def stage():
    assert sha256(raw_file.read_bytes()).hexdigest() == raw_digest
    with gzip.open(raw_file) as source:
        seeds = json.load(source)['seeds']
    ids = json.loads((pending/'source-bindings.json').read_bytes())['original_indices']
    positions = {seed:i for i,seed in enumerate(ids)}
    pilot = defaultdict(list)
    population = []
    for seed in ids:
        for k, cap in enumerate(seeds[seed]['caps']['caps']):
            transfer = seeds[seed]['transfers'][cap['group_index']]
            if transfer['kind'] == 'T0' and transfer['target'] in positions:
                row = (seed,k,transfer['target'])
                population.append(row)
                if seed in ids[:4]:
                    pilot[seed].append(row)
    assert len(population)==148 and sum(map(len,pilot.values()))==11

    output = f"""import {local}.Coverage97FromRootChecks
import {local}.ChartT0
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace {scope}
open {arena} {arena}.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)

/-- Exact data equality identifies a source chart with the certificate at its
published position in the assembled Fourier atlas. -/
theorem realizes_at (i : Fin charts.length) (a : RationalChart)
    (hr : (charts.get i).entry.2.val.radius = a.radius)
    (hc : ∀ j, (charts.get i).theta j = a.center j)
    (hf : ∀ j k, (charts.get i).frame j k = a.frame j k)
    (ho : ((charts.get i).orient : ℤ) = a.orientation) :
    AffineCaps.RealizesChart a (rows roots c1 other (ids i)) := by
  rw [rows_at_fourier]
  exact AffineCaps.realizes_affine a (charts.get i) (excludes_affine roots i) (c1 i) hr hc hf ho

end {scope}
"""
    put(mixed/'ChartT0AtAtlas.lean',output.encode())
    for seed, cases in pilot.items():
        declarations = []
        namespace = f'{scope}.Transfers{seed}'
        imports = [
            local+'.ChartT0AtAtlas',
            q+f'.PilotT0Seed{seed}',
            q+f'.PolarAtlasBatch.Seed{seed}.Tables',
            'Lean.Util.CollectAxioms',
        ]
        text = '\n'.join('import '+i for i in imports)+f"""

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace {namespace}
open {arena} {arena}.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
"""
        srcfile = NEW.joinpath(*q.split('.'),f'PilotT0Seed{seed}.lean')
        for _,cap,target in cases:
            a = f'Shard{seed}to{seed+1}.row{seed}cap{cap}'
            name = f'cap{cap}'
            declarations.append(name)
            assert f'def row{seed}cap{cap} :' in srcfile.read_text()
            text += f"""
/-- The published cap {cap} of seed {seed} transfers into seed {target} of the actual mixed atlas. -/
theorem {name} {{w : Fin 4 → ℝ}}
    (sphere : wnorm w = (rows roots c1 other {seed}).r)
    (hit : (Seed{seed}.caps {cap}).Hits (rows roots c1 other {seed}).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E {seed}
      (.seed (.t0 {target} {a}.winding)) w := by
  let src : Fin charts.length := ⟨{positions[seed]}, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨{positions[target]}, by rw [count]; decide⟩
  have source : ids src = {seed} := rfl
  have target : ids dst = {target} := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed{seed}.caps {cap}).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E {a}_valid
    (by unfold AffineCaps.NamesCap; decide +kernel) ?_ ?_ srcSphere srcHit
  · apply realizes_at roots c1 other src
    · decide +kernel
    · intro i
      fin_cases i <;> decide +kernel
    · intro i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    · decide +kernel
  · apply realizes_at roots c1 other dst
    · decide +kernel
    · intro i
      fin_cases i <;> decide +kernel
    · intro i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    · decide +kernel
"""
        text += '\n' + '\n'.join(f'#print axioms {name}' for name in declarations) + """
run_cmd do
  for decl in [""" + ', '.join('``'+n for n in declarations) + """] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
""" + f'\nend {namespace}\n'
        put(mixed/f'Transfers{seed}.lean',text.encode())
    return pilot, population


def check():
    pilot,population = stage()
    while not (finished('published-fourier-97-global-atlas-from-root-checks')
            and finished('published-t0-transfer-from-rational-endpoints')):
        time.sleep(30)
    results = {}
    for seed, cases in pilot.items():
        entry = f'{local}.Transfers{seed}'
        build(f'published-fourier-indexed-t0-caps-{seed}',JOINT,[entry],8)
        results[seed] = {k: read_audit(JOINT,entry,f'{scope}.Transfers{seed}.cap{k}')
                         for _,k,_ in cases}
    receipt = {'all_internal_T0_locators':population,'verified_pilot':results}
    put(t/'fourier-indexed-t0-from-original-atlas.json',(json.dumps(receipt,indent=2)+'\n').encode())


if __name__ == '__main__':
    check()
