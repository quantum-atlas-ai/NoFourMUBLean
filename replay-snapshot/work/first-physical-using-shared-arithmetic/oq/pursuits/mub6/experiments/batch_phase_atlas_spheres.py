"""Search and independently replay every cap tree in a pinned phase-atlas certificate."""

import argparse
import hashlib
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from cover_seed_atlas_spheres import load_cert, read_caps


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_record(name, record, binary, directory, max_depth, max_nodes):
    caps = read_caps(record)
    rows = [str(len(caps))]
    for cap in caps:
        rows.append(" ".join(map(str, (*cap.normal, cap.numerator, cap.denominator))))
    data = ("\n".join(rows) + "\n").encode("ascii")
    tree = directory / (name + ".c2")
    tmp = directory / (name + ".c2.part")
    out = directory / (name + ".json")
    base = {"record": name, "caps": len(caps), "atlas_sha256": EXPECTED_SHA256,
            "rows_sha256": digest(data)}
    # Reuse only via a new exact replay against the current cap rows.
    reuse = tree.is_file()
    for mode in (("verify",) if reuse else ("search", "verify")):
        target = tree if reuse else tmp
        cmd = [str(binary), mode, str(target), str(max_depth), str(max_nodes)]
        res = subprocess.run(cmd, input=data, capture_output=True, check=False)
        if res.returncode:
            receipt = dict(base, status="inconclusive" if mode == "search" else "invalid",
                           detail=res.stderr.decode().strip())
            out.write_text(json.dumps(receipt, sort_keys=True) + "\n")
            tmp.unlink(missing_ok=True)
            return receipt
    nodes, leaves, depth = map(int, res.stdout.split())
    if not reuse:
        tmp.replace(tree)
    receipt = dict(base, status="covered", nodes=nodes, leaves=leaves, depth=depth,
                   tree_sha256=digest(tree.read_bytes()))
    out.write_text(json.dumps(receipt, sort_keys=True) + "\n")
    return receipt


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--start", type=int, default=0)
    p.add_argument("--stop", type=int, default=2775)
    p.add_argument("--skip-edge", action="store_true")
    p.add_argument("--max-depth", type=int, default=28)
    p.add_argument("--max-nodes", type=int, default=8000000)
    args = p.parse_args()
    if not 0 <= args.start <= args.stop <= 2775 or args.jobs < 1:
        p.error("require a valid seed range and a positive job count")
    args.out.mkdir(parents=True, exist_ok=True)
    atlas = load_cert(ATLAS)
    records = [(f"seed-{i:04d}", atlas["seeds"][i]) for i in range(args.start, args.stop)]
    if not args.skip_edge:
        records.insert(0, ("edge-0000", atlas["edge"][0]))
    if not records:
        p.error("no records selected")
    def check(item):
        return check_record(*item, args.binary.resolve(), args.out, args.max_depth, args.max_nodes)
    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        receipts = list(ex.map(check, records))
    summary = {"atlas_sha256": EXPECTED_SHA256, "records": receipts}
    name = f"summary-{args.start}-{args.stop}{'-seeds' if args.skip_edge else '-edge'}.json"
    (args.out / name).write_text(json.dumps(summary, sort_keys=True) + "\n")
    n = sum(r["status"] == "covered" for r in receipts)
    print(f"{n}/{len(records)} records have an exact replayed cover", flush=True)
    if n != len(records):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
