"""Emit deterministic original-data Lean modules for the selected archived center witnesses."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from export_atlas_center_intervals import ROOT, render_side
from export_atlas_center_trig import render

ARCHIVE = ROOT / "pursuits/mub6/notes/phase-atlas-center-extremes"
OUTPUT = ROOT / "QatlibOpenQuestions/OpenQuestions/MUB6/CenterAtlasSamples"
CONSUMER = "QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasOrientedRootFromChecks"


def statement(side, positive):
    sign = "0 < (signature (sideMatrix (phase z))).im" if positive else "(signature (sideMatrix (phase z))).im < 0"
    value = "true" if positive else "false"
    return f"""/-- The actual published {side} root, determinant and prescribed orientation. -/
theorem {side}_oriented_root :
    ∃! z, z ∈ closedBall (rationalPoint {side}Center) {side}.ε ∧
      equations (rationalPoint {side}Theta) z = 0 ∧
      (sideMatrix (phase z)).det ≠ 0 ∧ {sign} :=
  checked_oriented_root {side} {side}Theta {side}Center {side}Side {side}Seed {value}
    {side}_checks (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
"""


def module(record, digest):
    index = record["seed_index"]
    name = f"Record{index:04d}"
    ns = "QatlibOpenQuestions.MUB6.SeedAtlas.Trig." + name
    text = render(record, namespace=name).replace(
        "public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTrigTrace",
        "public import " + CONSUMER,
    ).replace(
        "# Certified trigonometric values of the actual seed-zero angles",
        f"# Exact oriented roots of original source seed {index}\n\nInput SHA-256 {digest}.",
    )
    text += f"""
namespace {ns}

open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas.Center
open QatlibOpenQuestions.MUB6.SeedAtlas.Orientation Metric
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

"""
    for side in record["sides"]:
        text += render_side(side,str(index)) + statement(
            side["side"], (side["side"]=="horizontal") == (record["source_orientation"]==1)
        ) + "\n"
    return text + f"end {ns}\n"


def sample_records(archive):
    data = json.loads((archive/"selection.json").read_text())
    for filename, expected in sorted(data["pinned_capture_sha256"].items()):
        raw = (archive/filename).read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != expected:
            raise ValueError(f"input digest mismatch for {filename}")
        record = json.loads(gzip.decompress(raw))["record"]
        if filename != f"seed-{record['seed_index']:04d}.json.gz" or record["source_atlas_sha256"] != data["original_atlas_sha256"]:
            raise ValueError(f"record identity mismatch for {filename}")
        yield record,digest


def packed_records(bundle, manifest):
    summary=json.loads(gzip.decompress(manifest.read_bytes()))
    if hashlib.sha256(bundle.read_bytes()).hexdigest()!=summary["bundle_sha256"]:
        raise ValueError("center archive digest differs from its inventory")
    with gzip.open(bundle,"rb") as stream:
        for i,expected in summary["record_line_sha256"]:
            raw=stream.readline()
            if hashlib.sha256(raw).hexdigest()!=expected:
                raise ValueError(f"center payload digest differs at {i}")
            data=json.loads(raw)
            if data["seed"]!=i or data["record"]["seed_index"]!=i or data["record"]["source_atlas_sha256"]!=summary["original_atlas_sha256"]:
                raise ValueError(f"packed record identity mismatch at {i}")
            yield data["record"],expected
        if stream.readline():
            raise ValueError("center archive includes unbound extra entries")


def bound_record(raw, summary, expected):
    """Return a record whose raw bytes and source identity agree with the full inventory."""
    data = json.loads(raw)
    record = data["record"]
    index = record["seed_index"]
    fingerprint = hashlib.sha256(raw).hexdigest()
    if (data["seed"] != index or record["source_atlas_sha256"] != summary["original_atlas_sha256"]
            or fingerprint != expected.get(index)):
        raise ValueError(f"unbound center payload at {index}")
    return record, fingerprint


def single_record(path, manifest):
    """Read a retained member of the packed archive without requiring the full archive."""
    summary = json.loads(gzip.decompress(manifest.read_bytes()))
    expected = dict(summary["record_line_sha256"])
    yield bound_record(gzip.decompress(path.read_bytes()), summary, expected)


def retained_records(path, manifest):
    """Read an ordered subset of published center records, each bound to the full inventory."""
    summary = json.loads(gzip.decompress(manifest.read_bytes()))
    expected = dict(summary["record_line_sha256"])
    previous = -1
    with gzip.open(path, "rb") as stream:
        for raw in stream:
            record, digest = bound_record(raw, summary, expected)
            index = record["seed_index"]
            if index <= previous:
                raise ValueError(f"duplicate or unordered center payload at {index}")
            previous = index
            yield record, digest
    if previous == -1:
        raise ValueError("empty retained center archive")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    packed = parser.add_mutually_exclusive_group()
    packed.add_argument("--bundle", type=Path)
    packed.add_argument("--record", type=Path, help="one retained line of the packed center archive")
    packed.add_argument("--records", type=Path, help="an ordered subset of lines of the packed center archive")
    parser.add_argument("--manifest", type=Path)
    parser.add_argument("--start",type=int,default=0)
    parser.add_argument("--stop",type=int,default=2775)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--inventory",type=Path,help="also bind the generated module bytes for each selected record")
    args = parser.parse_args()
    if not 0<=args.start<args.stop<=2775:
        parser.error("expected a nonempty half-open source range within 0..2775")
    packed_input = args.bundle or args.record or args.records
    if packed_input and not (args.manifest and (args.output or args.inventory)):
        parser.error("bind the packed input with --manifest and supply --output or --inventory")
    folder=args.output if packed_input else (args.output or OUTPUT)
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
    if args.bundle:
        items = packed_records(args.bundle, args.manifest)
    elif args.record:
        items = single_record(args.record, args.manifest)
    elif args.records:
        items = retained_records(args.records, args.manifest)
    else:
        items = sample_records(args.archive)
    inventory=[]
    for record,digest in items:
        i=record["seed_index"]
        if not args.start<=i<args.stop: continue
        raw=module(record,digest).encode("utf-8")
        name=f"Record{i:04d}.lean"
        sha=hashlib.sha256(raw).hexdigest()
        if folder:
            (folder/name).write_bytes(raw)
        inventory.append([i,len(raw),sha])
        if not (args.bundle or args.records):
            print(name,sha)
    if args.inventory:
        manifest={"scope":"generated actual Lean inputs, numerical source bound separately",
                  "records":inventory,"total_bytes":sum(r[1] for r in inventory)}
        if args.bundle or args.records:
            source=json.loads(gzip.decompress(args.manifest.read_bytes()))
            manifest.update({k: source[k] for k in ("bundle_sha256","original_atlas_sha256","upstream_commit")})
        if args.records:
            manifest["retained_input_sha256"] = hashlib.sha256(args.records.read_bytes()).hexdigest()
        raw=(json.dumps(manifest,sort_keys=True,separators=(",",":"))+"\n").encode()
        with args.inventory.open("wb") as out,gzip.GzipFile(filename="",fileobj=out,mode="wb",mtime=0) as archive:
            archive.write(raw)
        print("bound generated modules",len(inventory),"bytes",manifest["total_bytes"])


if __name__ == "__main__":
    main()
