"""Consume the already audited tangent parameters in the released continuous-cover proof."""
from pathlib import Path
import json

from continue_proofs_dec03 import build, t

project = t/'sc175-native-shared-geometry'
base = project/'.lake/build/lib/lean/SC175Consumer/NextFive'
trace = json.loads(base.with_suffix('.trace').read_bytes())
assert not trace['synthetic']
assert any('NextFive.covered' in log['message'] and 'Quot.sound' in log['message'] for log in trace['log'])
name = '_private.SC175Consumer.NextFive.0.NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.NextFive.params'
assert name in json.loads(base.with_suffix('.ilean').read_bytes())['decls']
build('sc175-cover-from-audited-five-window-parameters', project, ['SC175Consumer.CoverFromAuditedParams'], 8)
