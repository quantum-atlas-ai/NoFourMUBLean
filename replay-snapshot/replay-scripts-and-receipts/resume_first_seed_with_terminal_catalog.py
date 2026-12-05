"""Register the generated catalog with the physical first-ball Lake package."""

import hashlib
import json
import time
import tomllib

from continue_proofs_dec03 import build, t

key = "first-seed-from-shared-arithmetic-and-complete-physical-graph"
log = t / (key + ".log")
mark = t / (key + ".exit")
expected = "MUB6Joint.Seed0TerminalCatalog"
package = t / "first-physical-using-shared-arithmetic/oq/.lake/mub6-joint/work/package"
catalog = package / "MUB6Joint/Seed0TerminalCatalog.lean"
config = package / "lakefile.toml"

while not mark.is_file() or mark.stat().st_mtime < log.stat().st_mtime:
    time.sleep(15)
assert mark.read_text().strip() != "0"
assert "/seed0-light-qa/.lake/build/lib/lean/MUB6Joint/Seed0TerminalCatalog.olean" in log.read_text()
checksum = hashlib.sha256(catalog.read_bytes()).hexdigest()
preflight = json.loads((t / "first-physical-using-shared-arithmetic"
                       / "certified-first-seed-source-preflight.json").read_bytes())
entry = preflight["source_bindings"][str(catalog.relative_to(package.parents[3]))]
assert entry["before_sha256"] == preflight["generated_catalog_sha256"]
assert entry["after_sha256"] == checksum
old = config.read_text()
lib, = tomllib.loads(old)["lean_lib"]
assert lib["name"] == "MUB6Joint"
if expected not in lib["globs"]:
    marker = '"MUB6Joint.Seed0Levels",'
    assert old.count(marker) == 2
    revised = old.replace(marker, marker + f' "{expected}",')
    updated, = tomllib.loads(revised)["lean_lib"]
    assert all(updated[key].count(expected) == 1 for key in ("roots", "globs"))
    assert all([x for x in updated[key] if x != expected] == lib[key] for key in ("roots", "globs"))
    pending = config.with_suffix(".toml.pending-catalog")
    pending.write_text(revised)
    pending.replace(config)
print(f"{expected} registered in {package}", flush=True)
build("first-terminal-registered-catalog-and-geometric-consumer", package,
      [expected, "MUB6Joint.FirstTerminal"], 8)
build(key, package, ["MUB6Joint.CertifiedFirstSeed"], 10)
