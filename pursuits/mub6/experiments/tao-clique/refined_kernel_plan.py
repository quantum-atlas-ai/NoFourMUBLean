"""Materialize checkpointable, serial named targets for the complete physical Tao 24–96 refinements."""

import argparse
import hashlib
import json
from pathlib import Path

from export_refined_transport_lean import lean_file, load_level, segment
from refined_transport import LEVELS, fixed_sources

PREFIX = "QatlibOpenQuestions.OpenQuestions.MUB6"
BRANCH = PREFIX + ".TaoRefinedSuite"
# Per-module costs remain well below the ordinary 1800 s module timeout.
# Two successive source modules share a runner job, then release the lane.
WIDTH = {24: 12288, 48: 16384, 96: 20480}
PROFILE_WIDTH = 384


def save(out, module, content, records, **fields):
    if not module.startswith(BRANCH + "."):
        raise ValueError("module escapes refinement scope")
    filename = module.rsplit(".", 1)[1] + ".lean"
    (out / filename).write_text(content)
    records.append(
        dict(
            module=module, sha256=hashlib.sha256(content.encode()).hexdigest(), **fields
        )
    )


def header(title, imports, namespace):
    return [
        "module",
        "",
        *["public import " + x for x in imports],
        "import Lean.Util.CollectAxioms",
        "",
        "/-!",
        "# " + title,
        "",
        "oq_supports: mub6",
        "-/",
        "",
        "@[expose] public section",
        "set_option autoImplicit false",
        "set_option warningAsError true",
        "set_option maxRecDepth 20000",
        "set_option maxHeartbeats 1000000",
        "",
        "namespace QatlibOpenQuestions.MUB6.TaoRefined",
        *(["namespace " + namespace] if namespace else []),
        "",
        "open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover",
        "",
    ]


def footer(theorem, namespace):
    return [
        "",
        "run_cmd do",
        f"  for a in ← Lean.collectAxioms ``{theorem} do",
        '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"',
        "",
        *(["end " + namespace] if namespace else []),
        "end QatlibOpenQuestions.MUB6.TaoRefined",
        "",
    ]


def physical_adapter(m, start, stop):
    ns = f"Adapter{m}From{start}"
    original = f"Profiles{m}_{start}_{stop}"
    lines = header(
        f"Physical Tao refinement profiles {m}, indices [{start},{stop})",
        [
            PREFIX + ".TaoRefinementPhysicalProfiles",
            PREFIX + f".TaoProfiles.Level{m}From{start}",
        ],
        ns,
    )
    lines += [
        "open TaoPhaseGrid TaoPhaseGrid." + original,
        "",
        "def certificates : Array (Array CertifiedCell) := #[",
    ]
    chunks = []
    for a in range(start, stop, 12):
        chunks.append(
            "  #["
            + ", ".join(f"⟨cell{i}, cell{i}_ok⟩" for i in range(a, min(a + 12, stop)))
            + "]"
        )
    lines += [
        ",\n".join(chunks) + "]",
        "",
        "def cell (j : Nat) : CertifiedCell :=",
        f"  let k := j-{start}",
        f"  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell{start}, cell{start}_ok⟩",
        "",
        "private def agrees (j : Nat) : Bool :=",
        f"  ((cell j).1.level == {m}) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level{m} j i)",
        "",
    ]
    groups = [(j, min(32, stop - j)) for j in range(start, stop, 32)]
    for j, size in groups:
        lines += [
            f"private theorem ok{j} : checkRange {j} agrees {size} = true := by decide +kernel",
            "",
        ]

    def join(i, j):
        if i + 1 == j:
            return "ok" + str(groups[i][0])
        mid = (i + j) // 2
        a = groups[i][0]
        b = groups[mid][0]
        c = sum(groups[j - 1])
        return f"(checked_append {a} agrees {b - a} {c - b}\n    {join(i, mid)} {join(mid, j)})"

    lines += [
        f"private theorem allOk : checkRange {start} agrees {stop - start} = true :=",
        "  " + join(0, len(groups)),
        "",
        f"theorem supply (j : Nat) (hlo : {start} ≤ j) (hhi : j < {stop}) :",
        f"    ∃ c : QuadraticCell, c.level = level{m}.m ∧ (∀ i, c.digits i = profileDigit level{m} j i) ∧",
        "      (c.linearCheck = true ∨ c.check = true) := by",
        f"  have h := checked_at {start} agrees allOk j hlo hhi",
        f"  have hg : (cell j).1.level = {m} ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level{m} j i := by",
        "    simpa [agrees] using h",
        "  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩",
    ]
    return "\n".join(lines + footer("supply", ns))


def cases(intervals, lines, var, result, lo, hi, indent="  "):
    if lo + 1 == hi:
        a, b = intervals[lo]
        lines.append(indent + "exact " + result(a, b))
        return
    mid = (lo + hi) // 2
    lines.append(indent + f"by_cases h{mid} : {var} < {intervals[mid][0]}")
    for a, b in ((lo, mid), (mid, hi)):
        lines.append(indent + "·")
        cases(intervals, lines, var, result, a, b, indent + "  ")


def aggregate(m, intervals, adapters, n_candidates, profiles):
    imports = [BRANCH + f".Range{m}From{a}" for a, b in intervals] + [
        BRANCH + f".Adapter{m}From{a}" for a, b in adapters
    ]
    ns = f"All{m}"
    lines = header(
        f"Every actual M={m} candidate has a physical classification", imports, ns
    )
    lines += [
        f"theorem inputs (n : Nat) (hn : n < 32*level{m}.parents) : Classified level{m} n := by",
        f"  have bound : n < {n_candidates} := hn",
    ]
    cases(
        intervals,
        lines,
        "n",
        lambda a, b: f"M{m}Range{a}to{b}.all_originals n (by omega) (by omega)",
        0,
        len(intervals),
    )
    lines += [
        "",
        f"theorem templates : HasProfiles level{m} := by",
        "  intro j hj",
        f"  have bound : j < {profiles} := hj",
    ]
    cases(
        adapters,
        lines,
        "j",
        lambda a, b: f"Adapter{m}From{a}.supply j (by omega) (by omega)",
        0,
        len(adapters),
    )
    lines += [
        "",
        f"theorem physical : PhysicalClassification level{m} :=",
        f"  physical_classification (s := level{m}) (by decide) templates inputs",
    ]
    return "\n".join(lines + footer("physical", ns))


def materialize(directory, output):
    output.mkdir(parents=True, exist_ok=True)
    _, profs = fixed_sources()
    records = []
    groups = []
    for m in LEVELS:
        state = load_level(directory, m)
        size = len(state.entries)
        intervals = [(a, min(a + WIDTH[m], size)) for a in range(0, size, WIDTH[m])]
        adapters = [
            (a, min(a + PROFILE_WIDTH, state.profiles))
            for a in range(0, state.profiles, PROFILE_WIDTH)
        ]
        if len(profs[m]["profiles"]) != state.profiles:
            raise ValueError("wrong M-level template registry")
        for a, b in intervals:
            module = BRANCH + f".Range{m}From{a}"
            save(
                output,
                module,
                lean_file([segment(state, a, b, 256)]),
                records,
                level=m,
                kind="candidates",
                start=a,
                stop=b,
            )
        for a, b in adapters:
            module = BRANCH + f".Adapter{m}From{a}"
            save(
                output,
                module,
                physical_adapter(m, a, b),
                records,
                level=m,
                kind="profile_bridge",
                start=a,
                stop=b,
            )
        save(
            output,
            BRANCH + f".All{m}",
            aggregate(m, intervals, adapters, size, state.profiles),
            records,
            level=m,
            kind="physical_full",
        )
        for i in range(0, len(intervals), 2):
            batch = [BRANCH + f".Range{m}From{a}" for a, b in intervals[i : i + 2]]
            # A few checked profile adapters share each job; prior native profile
            # artifacts are available in the locked numerical proof lane.
            jobs = (len(intervals) + 1) // 2
            first = i // 2 * len(adapters) // jobs
            last = (i // 2 + 1) * len(adapters) // jobs
            batch.extend(
                BRANCH + f".Adapter{m}From{a}" for a, b in adapters[first:last]
            )
            if i + 2 >= len(intervals):
                batch.append(BRANCH + f".All{m}")
            groups.append(
                {
                    "level": m,
                    "start": intervals[i][0],
                    "stop": intervals[min(i + 1, len(intervals) - 1)][1],
                    "modules": batch,
                }
            )
    lines = header(
        "Every unbiased Tao phase vector lies in a specific one of the 6,270 actual terminal boxes",
        [
            PREFIX + ".TaoM12FullPhysical",
            PREFIX + ".TaoUnbiasedTerminal",
            *[BRANCH + f".All{m}" for m in LEVELS],
        ],
        None,
    )
    lines += [
        "theorem terminal_original_cover (u : Fin 5 → ℝ)",
        "    (cube : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hu : UnbiasedPhases u) :",
        "    ∃ j : Fin 6270, InBox 96 (component 96 (level96.keptCode j.val)) u :=",
        "  cube_to_terminal TaoM12.all_originals_physical All24.physical All48.physical All96.physical u cube hu",
        "",
        "theorem terminal_flat_vector (w : Fin 6 → ℂ) (flat : ∀ i, ‖w i‖ = 1) (hu : ColumnUnbiased w) :",
        "    ∃ j : Fin 6270, ∃ u : Fin 5 → ℝ, InBox 96 (component 96 (level96.keptCode j.val)) u ∧",
        "      (∀ i : Fin 5, w i.succ = w 0 * TaoLinearEdge.phasor (u i)) :=",
        "  vector_to_terminal TaoM12.all_originals_physical All24.physical All48.physical All96.physical w flat hu",
    ]
    save(
        output,
        BRANCH + ".Terminal",
        "\n".join(lines + footer("terminal_flat_vector", None)),
        records,
        kind="terminal_full",
    )
    groups[-1]["modules"].append(BRANCH + ".Terminal")
    return {
        "format": 1,
        "candidate_count": sum(
            32 * len(load_level(directory, m).parents) for m in LEVELS
        ),
        "inputs": records,
        "jobs": groups,
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("manifest", type=Path)
    args = cli.parse_args()
    receipt = materialize(args.directory, args.output)
    args.manifest.write_text(json.dumps(receipt, indent=2) + "\n")
    print(
        len(receipt["inputs"]),
        "named modules",
        len(receipt["jobs"]),
        "serial jobs",
        hashlib.sha256(args.manifest.read_bytes()).hexdigest(),
        flush=True,
    )
