"""Fold the next actual SC175 window into all four original Group00 consumers."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
from time import sleep

from continue_proofs_dec03 import build, t

geometry = t / "sc175-upper-shared-geometry"
consumer = t / "sc175-upper-four-source-joint-70cd56c9"
sc = Path("SC175Consumer")
four = Path("MUB6Joint/Mixed")


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def verified(key):
    log, marker = (t / (key + suffix) for suffix in (".log", ".exit"))
    return (log.is_file() and marker.is_file() and marker.stat().st_mtime_ns >= log.stat().st_mtime_ns
            and marker.read_text().strip() == "0")


def await_checked(previous, row, col):
    label = f"{row:02}{col:02}"
    cell = f"Cell{row:02}_{col:02}"
    witness = t / f"sc175-cell{row:02}-{col:02}-continuous-receipt.json"
    aggregate_key = f"group00-four-enclosures-classified-on-{previous}-original-windows"
    window_key = f"sc175-window-{row:02}-{col:02}-at-published-radii"
    while not (witness.is_file() and verified(window_key) and verified(aggregate_key)):
        sleep(25)
    gate = read(witness)
    assert list(gate["original_roots"]) == [cell]
    assert gate["statement"] == f"NoFourMUBs.KernelAtlas.X.SC175.AuditCover.At{label}.recovered_at_bars"
    module = sc / f"AuditedBars{label}"
    assert digest(geometry / module.with_suffix(".lean")) == gate["source_sha256"]
    assert digest(geometry / ".lake/build/lib/lean" / module.with_suffix(".olean")) == gate["olean_sha256"]
    return module


def stage(previous, row, col):
    label = f"{row:02}{col:02}"
    now = previous + 1
    template = geometry / sc / f"RecoveredBars{previous}.lean"
    old = template.read_text()
    windows = re.findall(r"^import SC175Consumer.AuditedBars(\d{4})$", old, re.M)
    assert len(windows) == 1
    prev_label = windows[0]
    assert prev_label != label
    old_row, old_col = int(prev_label[:2]), int(prev_label[2:])
    all_priors = (geometry / sc / "RecoveredBars106.lean").read_text()
    assert f"Subslabs.Cell{row:02}_{col:02}\n" not in all_priors
    for i in range(107, previous + 1):
        older = (geometry / sc / f"RecoveredBars{i}.lean").read_text()
        assert f"import SC175Consumer.AuditedBars{label}\n" not in older
    replacements = (
        (f"RecoveredBars{previous-1}", f"RecoveredBars{previous}"),
        (f"AuditedBars{prev_label}", f"AuditedBars{label}"),
        (f"Extended{previous}\n", f"Extended{now}\n"),
        (f"Extended{previous-1}.recovered ++ At{prev_label}.recovered",
         f"Extended{previous}.recovered ++ At{label}.recovered"),
        (f"recovered.length = {previous}", f"recovered.length = {now}"),
        (f"⟨{previous-1},", f"⟨{previous},"),
        (f"({old_row},{old_col})", f"({row},{col})"),
        (f"has {previous} of", f"has {now} of"),
        (f"all {previous} audited", f"all {now} audited"),
    )
    for a, b in replacements:
        assert a in old, (a, template)
        old = old.replace(a, b)
    old = old.replace(f"At{prev_label}.recovered.length", f"At{label}.recovered.length")
    old = old.replace(f"Extended{previous-1}.count", f"Extended{previous}.count")
    old = old.replace(f"Extended{previous-1}.recovered.length ≤ {previous-1} :=",
                      f"Extended{previous}.recovered.length ≤ {previous} :=")
    group_module = sc / f"RecoveredBars{now}"
    (geometry / group_module.with_suffix(".lean")).write_text(old)
    group_lean = (consumer / four / f"FourPlaced{previous}.lean").read_text()
    changed = group_lean.replace(f"RecoveredBars{previous}", f"RecoveredBars{now}")
    changed = changed.replace(f"{previous} checked", f"{now} checked")
    changed = changed.replace(f"four_on_{previous}", f"four_on_{now}").replace(f"Extended{previous}", f"Extended{now}")
    four_module = four / f"FourPlaced{now}"
    (consumer / four_module.with_suffix(".lean")).write_text(changed)
    return group_module, four_module


def output(project, module, statement):
    root = project / ".lake/build"
    source = project / module.with_suffix(".lean")
    obj = root / "lib/lean" / module.with_suffix(".olean")
    trace = obj.with_suffix(".trace")
    written = read(trace)
    assert not written["synthetic"] and any(Path(p) == source for p, _ in written["inputs"])
    log = "\n".join(msg["message"] for msg in written["log"])
    audited = re.search(re.escape(f"'{statement}' depends on axioms:") + r"\s*\[([^\]]*)\]", log)
    assert audited
    axioms = re.findall(r"[\w.]+", audited[1])
    assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
    return {"statement": statement, "source_sha256": digest(source),
            "trace_sha256": digest(trace), "olean_sha256": digest(obj), "axioms": axioms}


def exact_import(project, consumer_module, source_project, expected_module):
    setup = project / ".lake/build/ir" / consumer_module.with_suffix(".setup.json")
    arts = read(setup)["importArts"][".".join(expected_module.parts)]
    [actual] = [Path(file) for row in arts for file in row if file.endswith(".olean")]
    actual = project / actual if not actual.is_absolute() else actual
    artifact = source_project / ".lake/build/lib/lean" / expected_module.with_suffix(".olean")
    assert digest(actual) == digest(artifact)
    return digest(actual)


if __name__ == "__main__":
    p, row, col = map(int, sys.argv[1:])
    single = await_checked(p, row, col)
    g, c = stage(p, row, col)
    now = p + 1
    build(f"group00-four-enclosures-classified-on-{now}-original-windows", consumer, [".".join(c.parts)], 8)
    previous = sc / f"RecoveredBars{p}"
    batch = output(geometry, g, f"NoFourMUBs.KernelAtlas.X.SC175.AuditCover.Extended{now}.recovered_at_bars")
    users = output(consumer, c, f"MUB6Joint.MixedFourier.SourceTube.four_on_{now}")
    receipt = {"window": [row, col], "count": now, "aggregate": batch, "four_enclosures": users,
               "previous_import_sha256": exact_import(geometry, g, geometry, previous),
               "new_window_import_sha256": exact_import(geometry, g, geometry, single),
               "aggregate_import_sha256": exact_import(consumer, c, geometry, g)}
    (t / f"fourier-group00-sc175-{now}-window-kernel.json").write_text(json.dumps(receipt, indent=2) + "\n")
