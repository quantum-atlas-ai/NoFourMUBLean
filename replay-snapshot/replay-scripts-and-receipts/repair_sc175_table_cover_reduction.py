"""Reduce the released table predicate componentwise in the shared Stage C package."""
from hashlib import sha256
from pathlib import Path
import json

from continue_proofs_dec03 import build,t
from prepare_sc175_shared_edge_geometry import render

project=t/'sc175-upper-shared-geometry'
module='X/SC175/Data'
source=project/'kernel_atlas/lean/KernelAtlas'/f'{module}.lean'
failure='sc175-cover-primitive-on-exact-root-data-8gib'
assert (t/f'{failure}.exit').read_text().strip()=='1'
assert 'Data.lean:154:60: Tactic `decide` failed to reduce' in (t/f'{failure}.log').read_text()
before=source.read_text()
assert render()[module]==before
old='theorem tabOK : tabB tab cfg pq L1 L2 L3 L4 L5 = true := by decide +kernel'
fixed='''theorem tabOK : tabB tab cfg pq L1 L2 L3 L4 L5 = true := by
  simp only [tabB, Bool.and_eq_true, decide_eq_true_eq]
  repeat' apply And.intro
  · norm_num [tab, cfg]
  · norm_num [tab]
  · norm_num [tab]
  · norm_num [tab]
  · norm_num [tab, pq]
  · norm_num [tab, pq]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel'''
assert before.count(old)==1
after='import Mathlib.Tactic.NormNum\n'+before.replace(old,fixed)
d=lambda s:sha256(s.encode()).hexdigest()
note=project/'share-tab-check-proof-repair.json'
with note.open('x') as fd:
    json.dump({'module':module,'before_sha256':d(before),'after_sha256':d(after),
               'old_proof':old,'new_proof':fixed,
               'reason':'Kernel decidability stalled at the signed rational projection of imported tab.epsU.'},fd,indent=2)
    fd.write('\n')
temp=source.with_suffix('.lean.next')
with temp.open('x') as fd:
    fd.write(after)
temp.replace(source)
build('sc175-cover-primitive-with-separated-table-checks',project,['SC175Consumer.CoverReplay'],8)
