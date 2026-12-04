"""Emit a Lean shard of T0 caps or of linear T1 caps over a half-open seed interval.

Use a fresh output file per shard. The JSON manifest binds the SHA-256 of
the pinned input and output to the ordered (seed, cap, transfer group, target,
winding) identifiers. Join manifest runs with --check-partition before claiming
complete index coverage. A real-kernel replay receipt is a separate requirement.
"""

import argparse
import hashlib
import json
from pathlib import Path

from atlas_affine_transfers import ARCHIVE_SHA, leading_orientation, lean_module, read_atlas

LIB = "QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer"


def keys(raw, start, stop, *, linear_t1=False):
    items = []
    for src in range(start, stop):
        seed = raw["seeds"][src]
        for pos, cap in enumerate(seed["caps"]["caps"]):
            group = cap["group_index"]
            transfer = seed["transfers"][group]
            if linear_t1:
                matched = (transfer["kind"] == "T1" and sorted(transfer["rows"]) == [0, 1, 2]
                           and sorted(transfer["cols"]) == [0, 1, 2])
            else:
                matched = transfer["kind"] == "T0"
            if matched:
                items.append([src, pos, group, transfer["target"], transfer["wind"]])
    return items


def geometry_digest(raw, item):
    """Bind all exact inputs used by this transfer without reserializing floating-point values."""
    src, cap, group, dst, _ = item
    ball = raw["seeds"][src]

    def geometry(seed):
        return {field: seed[field] for field in ("o", "r", "theta0", "Mth")}

    data = [
        item,
        geometry(ball),
        geometry(raw["seeds"][dst]),
        ball["caps"]["caps"][cap],
        ball["transfers"][group],
    ]
    encoded = json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()
    return hashlib.sha256(encoded).hexdigest()


def make_shard(raw, start, stop, output, manifest, *, linear_t1=False):
    if not 0 <= start < stop <= len(raw["seeds"]):
        raise ValueError("invalid half-open seed range")
    items = keys(raw, start, stop, linear_t1=linear_t1)
    scopes = [f"Seed{seed}Cap{cap}" for seed, cap, *_ in items]
    shard = "LinearShard" if linear_t1 else "Shard"
    ns = f"{LIB}.{shard}{start}to{stop}"
    chunks = [
        "module",
        "",
        f"public import {LIB}Shards",
        "public import Mathlib.Analysis.Real.Pi.Bounds",
        "import Lean.Util.CollectAxioms",
        "",
        "public section",
        "",
    ]
    for (seed, cap, *_), scope in zip(items, scopes):
        module = lean_module(raw, seed, cap, linear_t1=linear_t1)
        chunks.append(module[module.index("namespace " + LIB + "." + scope) :])
    chunks.extend([f"namespace {ns}", "", "open Finset", ""])
    names = []
    for (seed, cap, group, target, winding), scope in zip(items, scopes):
        ball = raw["seeds"][seed]
        sign = ball["o"]
        if linear_t1:
            sign = leading_orientation(sign, ball["transfers"][group]["g"])
        name = f"row{seed}cap{cap}"
        lo = scope + (".Lower" if any(winding) else ".Exact")
        hi = scope + (".Upper" if any(winding) else ".Exact")
        weight = scope + ".piWeight" if any(winding) else "0"
        names.append(f"⟨{name}, {name}_valid⟩")
        vec = "![" + ", ".join(map(str, winding)) + "]" if any(winding) else "(fun _ => 0)"
        chunks.extend(
            [
                f"noncomputable def {name} : ChartedEntry :=",
                f"  ⟨{seed}, {cap}, {group}, {target}, {vec}, {lo}.normal,",
                f"   ⟨{lo}.sourceCenter, {lo}.sourceFrame, {lo}.sourceRadius, {sign}⟩,",
                f"   ⟨{lo}.targetCenter, {lo}.targetFrame, {lo}.targetRadius, {raw['seeds'][target]['o']}⟩,",
                f"   {lo}.targetMap, {hi}.targetMap, {weight}⟩",
                "",
                f"theorem {name}_valid : {name}.Valid := by",
                "  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩",
                "  · intro i j",
            ]
        )
        if any(winding):
            chunks.extend(
                [
                    f"    have hq : ∀ t, ({name}.winding t : ℚ) = {lo}.wind t := by decide +kernel",
                    f"    have hr : ({name}.winding i : ℝ) = ({lo}.wind i : ℝ) := by exact_mod_cast hq i",
                    f"    simp only [ChartedEntry.sourceColumn, hr]",
                    f"    exact {scope}.frame_at_pi i j",
                    f"  · exact {scope}.maps_inside_pi",
                    "",
                ]
            )
        else:
            chunks.extend(
                [
                    f"    have h := congrArg (fun v : ℚ => (v : ℝ)) ({lo}.frame_eq i j)",
                    f"    by_cases hdim : j.val < 4 <;> simpa [{name}, ChartedEntry.sourceColumn,",
                    "      RationalChart.column, hdim] using h",
                    "  · intro z hz h1 hc",
                    f"    simpa [{name}, ChartedEntry.asEntry] using {lo}.maps_inside z hz h1 hc",
                    "",
                ]
            )
    locators = [f"({src}, {pos}, {grp}, {dst}, [{', '.join(map(str, w))}])" for src, pos, grp, dst, w in items]
    chunks.extend(
        [
            "noncomputable def checkedCharts : List {r : ChartedEntry // r.Valid} :=",
            "  [" + ", ".join(names) + "]",
            "",
            "noncomputable def charts : List ChartedEntry := checkedCharts.map Subtype.val",
            "theorem all_valid (r : ChartedEntry) (hr : r ∈ charts) : r.Valid := by",
            "  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hr",
            "  exact c.property",
            "",
            "noncomputable def certified : List {r : Entry // r.Holds} :=",
            "  checkedCharts.map fun c => ⟨c.val.asEntry, c.property.2.2.2.2⟩",
            "noncomputable def entries : List Entry := certified.map Subtype.val",
            "",
            "theorem keys_eq : entries.map Entry.key =",
            "    [" + ", ".join(locators) + "] := by rfl",
            "",
            "theorem all_entries (r : Entry) (hr : r ∈ entries) : r.Holds := by",
            "  exact all_certified certified r hr",
            "",
            "run_cmd do",
            "  let allowed := [``propext, ``Classical.choice, ``Quot.sound]",
            "  for axiomName in (← Lean.collectAxioms ``all_entries) do",
            '    unless axiomName ∈ allowed do throwError "unapproved axiom: {axiomName}"',
            "",
            "#print axioms all_entries",
            "#print axioms all_valid",
            f"end {ns}",
            "",
        ]
    )
    text = "\n".join(chunks)
    output.write_text(text)
    record = {
        "source_sha256": ARCHIVE_SHA,
        "source_seeds": [start, stop],
        "entries": items,
        "input_geometry_sha256": [geometry_digest(raw, item) for item in items],
        "module": output.name,
        "module_sha256": hashlib.sha256(text.encode()).hexdigest(),
        "theorem": ns + ".all_entries",
        "charted_theorem": ns + ".all_valid",
    }
    if linear_t1:
        record["kind"] = "linear-T1"
    manifest.write_text(json.dumps(record, separators=(",", ":")) + "\n")
    print(
        f"{'LINEAR_T1' if linear_t1 else 'T0'}_SHARD start={start} stop={stop} entries={len(items)} "
        f"winding={sum(any(x[-1]) for x in items)} module_sha256={record['module_sha256']}"
    )


def check_partition(raw, paths, start, stop, module_dir, *, linear_t1=False):
    records = sorted((json.loads(p.read_text()) for p in paths), key=lambda r: r["source_seeds"])
    expected = keys(raw, start, stop, linear_t1=linear_t1)
    kind = "linear-T1" if linear_t1 else "T0"
    items = []
    cursor = start
    for rec in records:
        lo, hi = rec["source_seeds"]
        if rec["source_sha256"] != ARCHIVE_SHA or lo != cursor or not lo < hi <= stop:
            raise ValueError("input mismatch, overlapping ranges or gap")
        if rec.get("kind", "T0") != kind or rec["entries"] != keys(raw, lo, hi, linear_t1=linear_t1):
            raise ValueError("manifest omits or changes an input record")
        if rec["input_geometry_sha256"] != [geometry_digest(raw, item) for item in rec["entries"]]:
            raise ValueError("bound source or target geometry differs")
        filename = rec["module"]
        if Path(filename).name != filename:
            raise ValueError("invalid module name")
        module_hash = hashlib.sha256((module_dir / filename).read_bytes()).hexdigest()
        if rec["module_sha256"] != module_hash:
            raise ValueError("Lean module differs from manifest")
        cursor = hi
        items.extend(rec["entries"])
    if cursor != stop or items != expected:
        raise ValueError("incomplete partition")
    print(f"{'LINEAR_T1' if linear_t1 else 'T0'}_PARTITION start={start} stop={stop} "
          f"entries={len(items)} shards={len(records)}")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate", type=Path)
    p.add_argument("start", type=int)
    p.add_argument("stop", type=int)
    p.add_argument("--module", type=Path)
    p.add_argument("--manifest", type=Path)
    p.add_argument("--check-partition", nargs="+", type=Path)
    p.add_argument("--module-dir", type=Path, help="directory of generated Lean shard modules")
    p.add_argument("--linear-t1", action="store_true",
                   help="select T1 caps whose rows and columns both use the leading seed")
    args = p.parse_args()
    atlas = read_atlas(args.certificate)
    if args.check_partition:
        if not args.module_dir:
            p.error("--check-partition needs --module-dir")
        check_partition(atlas, args.check_partition, args.start, args.stop, args.module_dir,
                        linear_t1=args.linear_t1)
    elif args.module and args.manifest:
        make_shard(atlas, args.start, args.stop, args.module, args.manifest,
                   linear_t1=args.linear_t1)
    else:
        p.error("provide a module and manifest destination or --check-partition")
