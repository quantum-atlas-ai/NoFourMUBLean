#!/usr/bin/env python3
"""Reconcile the local polar direction receipts with the released input inventory."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys

EDGE = "Edge0000"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
THEOREM = "QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.{}.sphereCovered"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def normalize(indices):
    """Encode a set of seed indices as disjoint half-open intervals."""
    runs = []
    for index in sorted(indices):
        if runs and index == runs[-1][1]:
            runs[-1][1] = index + 1
        else:
            runs.append([index, index + 1])
    return runs


def seed_range(bounds, seed_count):
    lo, hi = bounds
    require(type(lo) is int and type(hi) is int and 0 <= lo < hi <= seed_count,
            f"invalid seed interval {bounds}")
    return range(lo, hi)


def check_receipt(receipt, summary, inventory, seed_count, before):
    batch = summary["batch"]
    require(receipt["batch"] == batch and receipt["exit_code"] == 0, f"batch {batch}: unsuccessful receipt")
    bounds = receipt["source_interval"]
    require(bounds == summary["source_interval"], f"batch {batch}: interval mismatch")
    if batch == 64:
        # In the source generator the edge has no seed interval.
        require(bounds == [0, 0], "edge batch has a nonempty seed interval")
        wanted = [EDGE]
        indices = {seed_count}
    else:
        indices = set(seed_range(bounds, seed_count))
        wanted = [f"Seed{index:04d}" for index in sorted(indices)]

    records = receipt["records"]
    require(receipt["tags"] == wanted and set(records) == set(wanted),
            f"batch {batch}: tag/record mismatch")
    for tag in wanted:
        record = records[tag]
        require(record["theorem"] == THEOREM.format(tag), f"{tag}: unexpected theorem")
        require(record["input"] == inventory[tag], f"{tag}: source inventory mismatch")
        require(re.fullmatch(r"[0-9a-f]{64}", record["olean_sha256"]), f"{tag}: invalid object digest")
        require(isinstance(record["axioms"], list) and set(record["axioms"]) <= AXIOMS,
                f"{tag}: unexpected axiom list")

    after = before | indices
    for field, count in (("records", len(wanted)), ("new_distinct", len(indices - before)),
                         ("all_distinct_after", len(after))):
        require(summary[field] == count, f"batch {batch}: {field} mismatch")
    return after


def audit(notes):
    coverage = json.loads((notes / "phase-atlas-polar-local-coverage.json").read_bytes())
    packed = (notes / "phase-atlas-polar-lean-inputs.json.gz").read_bytes()
    require(hashlib.sha256(packed).hexdigest() == coverage["inventory_sha256"], "inventory digest mismatch")
    inventory = json.loads(gzip.decompress(packed))["records"]
    seed_count = len(inventory) - 1
    require(coverage["released_spheres"] == len(inventory) and EDGE in inventory, "release size/edge mismatch")

    sources = coverage["sources"]
    verified = set()
    for interval in sources["remote_kernel_intervals"]:
        verified.update(seed_range(interval, seed_count))
    for index in sources["local_indices"] + sources["named_kernel_ids"]:
        require(type(index) is int and 0 <= index < seed_count, f"invalid baseline seed {index}")
        verified.add(index)

    batches = coverage["batches"]
    batch_ids = [item["batch"] for item in batches]
    require(all(type(i) is int and 0 <= i <= 64 for i in batch_ids), "invalid batch number")
    require(len(set(batch_ids)) == len(batch_ids), "duplicate batch in coverage")
    require(bool(batches) and batch_ids[-1] == coverage["as_of_local_batch"], "last batch mismatch")
    expected = {f"polar-local-batch{i:02d}-receipt.json" for i in batch_ids}
    actual = {p.name for p in notes.glob("polar-local-batch*-receipt.json")}
    require(actual == expected, f"receipt inventory differs: {sorted(actual ^ expected)}")
    for summary in batches:
        name = f"polar-local-batch{summary['batch']:02d}-receipt.json"
        verified = check_receipt(json.loads((notes / name).read_bytes()), summary, inventory, seed_count, verified)

    edge_verified = seed_count in verified
    intervals = normalize(verified - {seed_count})
    missing = set(range(seed_count)) - verified
    require(coverage["verified_boundary_edge"] is edge_verified, "edge evidence mismatch")
    require(coverage["verified_seed_intervals_half_open"] == intervals, "verified seed intervals mismatch")
    require(coverage["verified_distinct_spheres"] == len(verified), "distinct sphere count mismatch")
    return {"verified_distinct_spheres": len(verified), "released_spheres": len(inventory),
            "verified_seed_intervals_half_open": intervals, "missing_seed_count": len(missing),
            "missing_seed_intervals_half_open": normalize(missing), "verified_boundary_edge": edge_verified}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--notes", default=Path(__file__).resolve().parents[1] / "notes", type=Path)
    try:
        result = audit(parser.parse_args().notes)
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"invalid polar evidence: {error}", file=sys.stderr)
        return 1
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
