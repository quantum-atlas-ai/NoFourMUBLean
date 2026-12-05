"""Check that the original atlas lookup consumes the closed-ball theorem."""
import time
from continue_proofs_dec03 import build, strict, t

key = 'group00-certified-original-2346-closed-ball-kernel'
log, receipt = t / (key + '.log'), t / (key + '.exit')
while not (receipt.is_file() and log.is_file() and
           receipt.stat().st_mtime >= log.stat().st_mtime and receipt.read_text().strip() == '0'):
    time.sleep(30)
build('group00-original-2346-global-atlas-consumer-kernel',
      strict / '.lake/mub6-joint/work/package', ['MUB6Joint.PilotBox.CertifiedMatched2346'], 8)
