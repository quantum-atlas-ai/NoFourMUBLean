"""Generate and freeze the original source rows for all 274,170 seed-0 label pairs."""

import argparse
import json
import subprocess
import sys
from pathlib import Path

from check_seed0_first_order_pair import inputs
from seed0_integer_rows import module as row_module

SCIENCE = Path(__file__).resolve().parents[3]
TAO = Path(__file__).resolve().parent / "tao-clique"
sys.path.insert(0, str(TAO))
from refined_ci_package import (
    IMPORT,
    canonical,
    clean_bundle,
    git_bytes,
    release_after_job,
    remote_workflow,
    sha,
)

PREFIX = "QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows."
BASE = "pursuits/mub6/notes/seed0-row-kernel-schedule.json"
LANE = "mub6-seed0-rows"
TAGS = "SEED0_PAIR"
LABELS = 741
MAX_PAIRS = 900
JOBS = 35
MAX_MODULES = 14
MATHEMATICS = "9b481f75858d438c4850ff317615abbd5f01d58e"
VERIFIER = "ed1e730118d766321267c3366efc9b6f33aed269"


def tri(n):
    return n * (n - 1) // 2


def stretches():
    out = []
    first = 0
    while first < LABELS:
        stop = first + 1
        while stop < LABELS and tri(stop + 1) - tri(first) <= MAX_PAIRS:
            stop += 1
        out.append((first, stop))
        first = stop
    return out


def batches(spans):
    # Make equal-work cuts in original triangular rank while limiting setup work.
    first = 0
    out = []
    total = tri(LABELS)
    for i in range(JOBS):
        left = JOBS - i - 1
        low = max(first + 1, len(spans) - MAX_MODULES * left)
        high = min(first + MAX_MODULES, len(spans) - left)
        stop = min(
            range(low, high + 1),
            key=lambda j: abs(tri(spans[j - 1][1]) * JOBS - total * (i + 1)),
        )
        out.append(spans[first:stop])
        first = stop
    if first != len(spans):
        raise ValueError("batch partition omitted a source interval")
    return out


def join_module(entries, theorem, complete=False):
    ranges = [(a, b, declaration) for a, b, _, declaration in entries]
    first, stop = ranges[0][0], ranges[-1][1]
    while len(ranges) > 1:
        nxt = []
        for j in range(0, len(ranges), 2):
            a, b, x = ranges[j]
            if j + 1 == len(ranges):
                nxt.append((a, b, x))
                continue
            m, c, y = ranges[j + 1]
            if m != b:
                raise ValueError("noncontiguous original rows")
            nxt.append((a, c, f"(join_rows {a} {b - a} {c - b} {x} {y})"))
        ranges = nxt
    lines = [
        "module",
        "",
        *(f"public import {name}" for _, _, name, _ in entries),
        "import Lean.Util.CollectAxioms",
        "",
        "/-! Fixed original seed-0 physical rows.",
        "oq_supports: mub6",
        "-/",
        "",
        "@[expose] public section",
        "set_option autoImplicit false",
        "set_option warningAsError true",
        "namespace QatlibOpenQuestions.MUB6.Seed0Support",
        "",
        f"theorem {theorem} : RowRange {first} {stop - first} :=",
        "  " + ranges[0][2],
        "",
    ]
    audit = [theorem]
    if complete:
        lines += [
            "theorem all_actual_pairs (a b : Fin 741) : labelsPhysical a b :=",
            f"  labels_of_complete_range {theorem} a b",
            "",
        ]
        audit.append("all_actual_pairs")
    lines += [
        "run_cmd do",
        "  for n in #[" + ", ".join("``" + n for n in audit) + "] do",
        "    for a in ← Lean.collectAxioms n do",
        '      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"',
        "",
        "end QatlibOpenQuestions.MUB6.Seed0Support",
        "",
    ]
    return "\n".join(lines)


def materialize(directory):
    directory.mkdir(parents=True, exist_ok=True)
    seed, phases = inputs()
    pieces = stretches()
    parts = batches(pieces)
    jobs = []
    sources = {}
    groups = []

    def write(name, text):
        path = Path(*name.split(".")).with_suffix(".lean")
        data = text.encode()
        (directory / path.name).write_bytes(data)
        sources[str(path)] = sha(data)

    for index, intervals in enumerate(parts):
        names = []
        for a, b in intervals:
            name = PREFIX + f"Rows{a}To{b}"
            write(name, row_module(seed, phases, a, b))
            names.append((a, b, name, f"rows{a}To{b}"))
        first, stop = intervals[0][0], intervals[-1][1]
        group = PREFIX + f"Batch{index:03}"
        prop = f"physicalBatch{index:03}"
        write(group, join_module(names, prop))
        groups.append((first, stop, group, prop))
        jobs.append(
            {
                "level": 0,
                "start": tri(first),
                "stop": tri(stop),
                "row_first": first,
                "row_stop": stop,
                "modules": [n for _, _, n, _ in names] + [group],
            }
        )
    final = PREFIX + "AllRows"
    write(final, join_module(groups, "all_rows", complete=True))
    jobs[-1]["modules"].append(final)
    return {
        "unit": "seed-0 unordered label pairs",
        "labels": LABELS,
        "pairs": tri(LABELS),
        "source_ranges": len(pieces),
        "inputs": sources,
        "jobs": jobs,
    }


def row_workflow():
    return remote_workflow(
        JOBS,
        name="Verify physical edges for all seed-0 labels",
        group="oq-mub6-seed0-physical-rows",
        lane=LANE,
        index="SEED0_JOB_INDEX",
        memory_mib=2688,
        prepare_only=True,
    )


def row_cache_helper():
    template = git_bytes(VERIFIER, ".gitea/scripts/mub6-private-cache.py").decode()
    old_lane = "mub6-tao-profiles"
    if template.count(old_lane) != 2 or template.count("MINIMUM = 3072") != 1:
        raise ValueError("unexpected frozen private-checkout helper")
    return release_after_job(
        template.replace(old_lane, LANE).replace(
            "MINIMUM = 3072", 'MINIMUM = 2048 if "--prepare-only" in sys.argv else 2688'
        )
    )


def package(output, directory, plan):
    head = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=SCIENCE, text=True
    ).strip()
    science = {}
    generated = {
        name: (directory / Path(name).name).read_bytes() for name in plan["inputs"]
    }
    if {k: sha(data) for k, data in generated.items()} != plan["inputs"]:
        raise ValueError("generated source digest mismatch")
    schedule = git_bytes(head, BASE)
    if json.loads(schedule) != plan:
        raise ValueError(
            "regenerated schedule differs from committed scientific record"
        )
    visited = set()

    def visit(module):
        if module in visited:
            return
        visited.add(module)
        name = module.replace(".", "/") + ".lean"
        if module.startswith("QatlibOpenQuestionsTests."):
            name = "verification/" + name
        data = generated.get(name)
        if data is None:
            data = git_bytes(head, name)
            science[name] = sha(data)
        for line in data.decode().splitlines():
            im = IMPORT.match(line)
            if im and im[1].startswith("QatlibOpenQuestions."):
                visit(im[1])

    warmup = {
        "0": ["QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PhysicalGraph"],
        "1": ["QatlibOpenQuestionsTests.MUB6Seed0FirstIntegerRows"],
        "34": ["QatlibOpenQuestionsTests.MUB6Seed0FinalIntegerRow"],
    }
    visit(PREFIX + "AllRows")
    for modules in warmup.values():
        for module in modules:
            visit(module)
    for name, digest in science.items():
        if sha(git_bytes(MATHEMATICS, name)) != digest:
            raise ValueError(
                f"the committed source changed from the verified mathematics: {name}"
            )
    for name in [
        BASE,
        "pursuits/mub6/notes/seed0-stagec-geometry.json.gz",
        *(
            "pursuits/mub6/experiments/" + f
            for f in (
                "seed0_integer_rows.py",
                "seed0_pair_batches.py",
                "seed0_support_graph.py",
                "check_seed0_first_order_pair.py",
                "export_stagec_seed0_graph.py",
            )
        ),
        "lake-manifest.json",
        "lean-toolchain",
        "qatlib-env.toml",
        "python/pyproject.toml",
    ]:
        science[name] = sha(git_bytes(head, name))
    if any(name[:-5].replace("/", ".") not in visited for name in generated):
        raise ValueError("aggregate omitted a generated source")
    scripts = output / ".gitea/scripts"
    workflows = output / ".gitea/workflows"
    scripts.mkdir(parents=True, exist_ok=True)
    workflows.mkdir(parents=True, exist_ok=True)
    scoped = git_bytes(VERIFIER, "lakefile.toml")
    (output / "lakefile.toml").write_bytes(scoped)
    bundle = clean_bundle(generated)
    bundle_name = "seed0-physical-rows.tar.gz"
    (scripts / bundle_name).write_bytes(bundle)
    lock = {
        "scientific_head": head,
        "mathematical_head": MATHEMATICS,
        "warmup": warmup,
        "schedule_path": BASE,
        "schedule_sha256": sha(schedule),
        "bundle": bundle_name,
        "bundle_sha256": sha(bundle),
        "scoped_lake_sha256": sha(scoped),
        "science_files": science,
        "generated": plan["inputs"],
        "receipt_tag": TAGS,
    }
    (scripts / "refined-inputs.json").write_bytes(canonical(lock))
    (scripts / "refined_job.py").write_bytes(
        git_bytes(head, "pursuits/mub6/experiments/tao-clique/refined_job.py")
    )
    (scripts / "mub6-private-cache.py").write_text(row_cache_helper())
    (workflows / "build.yml").write_text(row_workflow())
    return lock


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("sources", type=Path)
    cli.add_argument("schedule", type=Path)
    cli.add_argument("--package", type=Path)
    args = cli.parse_args()
    plan = materialize(args.sources)
    args.schedule.write_bytes(canonical(plan))
    print(
        "source ranges",
        plan["source_ranges"],
        "pair count",
        plan["pairs"],
        "jobs",
        len(plan["jobs"]),
    )
    if args.package:
        lock = package(args.package, args.sources, plan)
        print(
            "scientific",
            lock["scientific_head"],
            "bundle",
            lock["bundle_sha256"],
            "generated",
            len(lock["generated"]),
        )
