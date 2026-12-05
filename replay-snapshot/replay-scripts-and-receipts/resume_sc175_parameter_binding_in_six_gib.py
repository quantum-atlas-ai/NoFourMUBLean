"""Retry the same named checked tangent parameters after an observed memory-limit stall."""
import re
import subprocess
import time

from continue_proofs_dec03 import build, env, t

KEY = 'sc175-bind-light-parameter-inequalities-to-original-tangent'
BASE = t/'sc175-native-shared-geometry'
LOG = t/(KEY+'.log')
STATUS = t/(KEY+'.exit')
match = re.search(r'Running as unit: (qatlib-lean-build-[a-z0-9-]+\.scope)', LOG.read_text())
assert match, 'No scope was recorded for this attempt'
scope = match[1]

while True:
    active = subprocess.run(['systemctl','--user','is-active','--quiet',scope],env=env).returncode==0
    if not active and STATUS.is_file() and STATUS.stat().st_mtime_ns >= LOG.stat().st_mtime_ns:
        break
    time.sleep(10)
if STATUS.read_text().strip() != '0':
    build(KEY, BASE, ['SC175Consumer.BoundLiteralParams'], 6)
