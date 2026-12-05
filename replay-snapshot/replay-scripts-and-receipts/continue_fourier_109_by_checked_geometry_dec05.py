"""Check the smallest SC175 geometry target before importing it into the current atlas."""
import subprocess
import sys
from pathlib import Path

from continue_proofs_dec03 import build, t

geometry = t / "sc175-upper-shared-geometry"
checked = t / "sc175-cell04-11-continuous-receipt.json"
module = "SC175Consumer.RecoveredBars109"

if __name__ == "__main__":
    assert checked.is_file() and (geometry / "SC175Consumer/RecoveredBars109.lean").is_file()
    for cap in (6, 8):
        key = f"sc175-109-published-radii-geometry-{cap}gib"
        try:
            build(key, geometry, [module], cap)
            break
        except RuntimeError:
            text = (t / (key + ".log")).read_text()
            if cap == 8 or not any(reason in text for reason in ("excessive memory", "code 137", "oom")):
                raise
    subprocess.run([sys.executable, "-Bu", t / "extend_original_four_sc175_to_109_dec05.py"], check=True)
