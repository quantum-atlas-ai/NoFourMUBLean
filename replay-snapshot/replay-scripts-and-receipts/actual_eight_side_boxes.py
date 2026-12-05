"""Admit concrete side bounds as soon as their actual analytic prerequisite has compiled."""
from continue_proofs_dec03 import t,build
from pathlib import Path
import json
qa=t/'group00-geometry-qa';base=Path('MUB6Joint/SideSigns')
trace=json.loads((qa/'.lake/build/lib/lean'/base/'Bounds.trace').read_bytes());assert not trace['synthetic'] and any("'MUB6Joint.SideSigns.sign_bound' depends on axioms: [propext, Classical.choice, Quot.sound]" in x['message'] for x in trace['log'])
for n in [2346,2569,2598,2634]:
 for label in ['Right','Lower']:
  mod=f'Seed{n}{label}.lean';assert (qa/base/mod).read_bytes()==(t/'pilot-signed-physical'/base/mod).read_bytes()
 build(f'source-signs-{n}',qa,[f'MUB6Joint.SideSigns.Seed{n}Right',f'MUB6Joint.SideSigns.Seed{n}Lower'])
