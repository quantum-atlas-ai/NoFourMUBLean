"""Bind the actual (0,297) edge and geometry adapter to the relaxed 408-label graph."""
from pathlib import Path
import hashlib
import json
import re
import sys
import time

from assemble_actual_sc175_upper_join import EDGES, GEO, NEW, copy_git_deps, package_manifest, put, requirement
from certify_sc175_relaxed_graph import PROJECT as COLOR
from continue_proofs_dec03 import build, done, t

AREA=Path('KernelAtlas/X/SC175/ColorRelaxation')
MODULE='.'.join(AREA.parts)
NAMESPACE='NoFourMUBs.'+MODULE
PHYSICAL=t/'sc175-relaxed-physical-edge-qa'


def configure():
    evidence=json.loads((t/'sc175-relaxed-edge-layout.json').read_bytes())
    orth=[int(x,16) for x in evidence['orth']]
    cross=[int(x,16) for x in evidence['cross']]
    assert not (orth[0]>>297&1) and not (orth[297]&1)
    assert (cross[0]>>297&1)==(cross[297]&1)==1
    mandated=dict(json.loads((t/'sc175-pair-hints/HOr.json').read_bytes())[0])[297]
    assert mandated
    original=EDGES/'KernelAtlas/X/SC175/PhysicalRows/Pair0297.lean'
    assert f'if j = 297 then {hex(mandated)} else 0' in original.read_text()

    edge=f"""import {MODULE}.Data
import KernelAtlas.X.SC175.UpperPairs.Decision
import KernelAtlas.X.SC175.PhysicalRows.Pair0297
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace {NAMESPACE}
open NoFourMUBs.KernelAtlas

/-- On the same published pair, the relaxed graph retains U and reuses the checked original O witness. -/
theorem pair0297 :
    UpperPairs.decision tab cfg pq t2cfg tq2 labs2 orth cross 0 297 {hex(mandated)} 0 = true := by
  have physical := SparseEdges.Row000.pair_uses_joint.2.2.1
  change jointOB tab cfg pq t2cfg tq2 (labs2.getD 0 labD)
    (labs2.getD 297 labD) {hex(mandated)} = true at physical
  have retained : ((cross 0).testBit 297 && (cross 297).testBit 0) = true := by
    decide +kernel
  simp only [UpperPairs.decision, physical, retained, Bool.or_true, Bool.true_or, Bool.and_self]

#print axioms pair0297
run_cmd do
  for ax in ← Lean.collectAxioms ``pair0297 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
end {NAMESPACE}
"""
    put(PHYSICAL/AREA/'Pair0297.lean',edge.encode())
    path=NEW/'pursuits/mub6/sources/no-four-mubs/sc175/ReleasedGraph.lean'
    transport=path.read_text().replace('ColorCertificate','ColorRelaxation')
    transport=transport.replace('noTwoReleased','noTwoRelax')
    transport=transport.replace('oR2 b','orth b').replace('uR2 b','cross b')
    transport=transport.replace('the published SC175 graph','the relaxed SC175 graph')
    assert 'apply no_two_six' in transport and 'oR2' not in transport and 'uR2' not in transport
    put(t/'sc175-relaxed-edge-geometry/NoTwoStage.lean',transport.encode())
    print('Staged (0,297) with the audited original orthogonality witness and the relaxed U bit in both directions.',flush=True)


def build_pair():
    while not done('sc175-relaxed-color-graph-check'):
        time.sleep(15)
    manifest=package_manifest(EDGES)
    for item in manifest['packages']:
        item['inherited']=True
    manifest['packages'] += [requirement('Mub6Sc175EdgesArithmetic',PHYSICAL,EDGES),
                             requirement('Mub6RelaxedColorReplay',PHYSICAL,COLOR)]
    manifest['name']='Mub6RelaxedPhysicalReplay'
    put(PHYSICAL/'lake-manifest.json',(json.dumps(manifest,indent=2)+'\n').encode())
    put(PHYSICAL/'lean-toolchain',(NEW/'lean-toolchain').read_bytes())
    conf='''name = "Mub6RelaxedPhysicalReplay"
[[require]]
name = "Mub6Sc175EdgesArithmetic"
path = "../sc175-pure-edge-arithmetic"
[[require]]
name = "Mub6RelaxedColorReplay"
path = "../sc175-relaxed-color-qa"
[[lean_lib]]
name = "KernelAtlas"
roots = ["KernelAtlas.X.SC175.ColorRelaxation.Pair0297"]
globs = ["KernelAtlas.X.SC175.ColorRelaxation.Pair0297"]
'''
    put(PHYSICAL/'lakefile.toml',conf.encode())
    copy_git_deps(PHYSICAL,manifest['packages'],(EDGES,NEW))
    build('sc175-relaxed-real-edge-00-297',PHYSICAL,[MODULE+'.Pair0297'],4)


if __name__=='__main__':
    configure()
    if '--run' in sys.argv:
        build_pair()
