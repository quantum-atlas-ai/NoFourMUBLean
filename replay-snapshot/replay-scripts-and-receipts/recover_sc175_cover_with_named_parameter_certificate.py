"""Retry the published cover using the independently checked exact tangent parameters."""
from pathlib import Path
from shutil import copy2
import time
from continue_proofs_dec03 import build, t

base = t / 'sc175-native-shared-geometry'
key = 'sc175-cover-from-audited-five-window-parameters'
bound = 'sc175-bind-light-parameter-inequalities-to-original-tangent'


def result(name):
    marker, log = (t / (name + suffix) for suffix in ('.exit', '.log'))
    if marker.exists() and log.exists() and marker.stat().st_mtime_ns >= log.stat().st_mtime_ns:
        return marker.read_text().strip()
    return None


while True:
    old = result(key)
    if old == '0':
        raise SystemExit('The original named parameter replay and cover passed.')
    if old is not None and result(bound) == '0':
        break
    time.sleep(30)

source = base / 'SC175Consumer/CoverFromAuditedParams.lean'
text = source.read_text()
assert 'closeMainGoalUsing' in text
retained = t / 'earlier-interrupted-builds' / 'SC175-CoverFromAuditedParams-private-import.lean'
if not retained.exists():
    copy2(source, retained)
old = ('import SC175Consumer.NextFive\n'
       'import Lean.Elab.Tactic.BuiltinTactic\n')
assert text.count(old) == 1
text = text.replace(old, 'import SC175Consumer.BoundLiteralParams\n')
start = text.index('/-- Reuse the Lean-checked tangent parameter')
end = text.index('private theorem nonnegative_bar', start)
text = text[:start] + '''/-- The original tangent parameters checked by the independent rational replay. -/
theorem parameter_check : T2ParOK cfg pq t2cfg tq2 := BoundLiteralParams.checked

''' + text[end:]
source.write_text(text)
build(key, base, ['SC175Consumer.CoverFromAuditedParams'], 4)
