from pathlib import Path
from time import sleep
import sys
from continue_proofs_dec03 import t,build
key="integer-denominator-gram-sound-for-the-original-cap-certificate"
log,mark=(t/(key+suffix) for suffix in (".log",".exit"))
while not (log.is_file() and mark.is_file() and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns):
    sleep(25)
if mark.read_text().strip()!="0":
    raise RuntimeError(f"the soundness module requires repair: {log}")
build("integer-gram-on-original-same-corner-caps-of-seed1",t/"oq-mub6-70cd56c9",
      ["QatlibOpenQuestions.OpenQuestions.MUB6.AtlasIntegerGramPilot"],4)
