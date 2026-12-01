"""Export Lean inputs and original-index ranges from the fixed, source-ordered M=12 transport."""

import argparse
import hashlib
import json
from pathlib import Path

from m12_transport import DEFAULT_PROFILES, EXPONENTS, ORDER, PERMS, profile_level, read


def table(values):
    nums = list(map(int, values))
    return (
        "#["
        + ",\n ".join(
            "#[" + ", ".join(hex(x) for x in nums[i : i + 16]) + "]"
            for i in range(0, len(nums), 16)
        )
        + "]"
    )


def pack(values, width, block_size=16):
    vals = list(map(int, values))
    if any(x < 0 or x >= (1 << width) for x in vals):
        raise ValueError("packed value overflows")
    return [
        sum(v << (width * k) for k, v in enumerate(vals[i : i + block_size]))
        for i in range(0, len(vals), block_size)
    ]


def base(data, profiles):
    exponent_codes = [
        sum(int(EXPONENTS[j, c]) << (2 * j) for j in range(5)) for c in range(6)
    ]
    parent_masks = [0] * ((6**5 + 63) // 64)
    for p in data.parents:
        parent_masks[int(p) // 64] |= 1 << (int(p) % 64)
    forward = [sum(v << (3 * i) for i, v in enumerate(p)) for p in PERMS]
    inverse = [sum(p.index(v) << (3 * v) for v in range(5)) for p in PERMS]
    profile_rows = [r[0] for r in profiles]
    raw = {
        "retainedWords": pack(data.retained, 18),
        "parentWords": parent_masks,
        "profileWords": pack(profile_rows, 18),
        "forwardWords": pack(forward, 15),
        "inverseWords": pack(inverse, 15),
        "columnWords": exponent_codes,
    }
    lines = [
        "module",
        "",
        "public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover",
        "",
        "/-!",
        "# Published M=12 source parents, retained boxes, profiles and permutations",
        "",
        "oq_supports: mub6",
        "-/",
        "",
        "@[expose] public section",
        "namespace QatlibOpenQuestions.MUB6.TaoM12",
        "",
        "def lookup (t : Array (Array Nat)) (i : Nat) : Nat := (t.getD (i/16) #[]).getD (i%16) 0",
        "",
        "def unpack (t : Array (Array Nat)) (w i : Nat) : Nat := (lookup t (i/16) >>> (w*(i%16))) % (2^w)",
        "",
    ]
    for k, vs in raw.items():
        lines += [f"def {k} : Array (Array Nat) :=", table(vs), ""]
    lines += ["end QatlibOpenQuestions.MUB6.TaoM12", ""]
    return "\n".join(lines)


def shard(data, lo, hi, step):
    if not 0 <= lo < hi <= ORDER or step <= 0:
        raise ValueError("invalid original M=12 range")
    name = f"Range{lo}to{hi}"
    lines = [
        "module",
        "",
        "public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12Transport",
        "import Lean.Util.CollectAxioms",
        "",
        "/-!",
        f"# Source M=12 boxes [{lo}, {hi})",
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
        "namespace QatlibOpenQuestions.MUB6.TaoM12",
        f"namespace {name}",
        "",
        "open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover",
        "",
        "def recordWords : Array (Array Nat) :=",
        table(pack(data.records[lo:hi], 23)),
        "",
        f"def record (n : Nat) : Nat := unpack recordWords 23 (n-{lo})",
        "",
        "private def good (n : Nat) : Bool := checkEntry n (record n)",
        "",
    ]
    groups = [(i, min(step, hi - i)) for i in range(lo, hi, step)]
    for start, length in groups:
        lines += [
            f"private theorem ok{start} : checkRange {start} good {length} = true := by decide +kernel",
            "",
        ]

    def join(a, b):
        if b - a == 1:
            return "ok" + str(groups[a][0])
        k = (a + b) // 2
        start = groups[a][0]
        mid = groups[k][0]
        end = groups[b - 1][0] + groups[b - 1][1]
        return f"(checked_append {start} good {mid - start} {end - mid}\n    {join(a, k)} {join(k, b)})"

    lines += [
        f"private theorem allChecked : checkRange {lo} good {hi - lo} = true :=",
        "  " + join(0, len(groups)),
        "",
        f"theorem classified (n : Nat) (hs : {lo} ≤ n) (he : n < {hi}) (hp : survivingParent n = true) :",
        "    (∃ k : Fin 24240, retainedId k = n) ∨",
        "      ∃ j : Fin 747, ∃ c : Fin 6, ∃ p : Fin 5 ≃ Fin 5, ∃ neg : Bool, ∃ w : Fin 5 → ℤ,",
        "        OriginalMatch n c j p neg w := by",
        "  apply classified_of_checked (record := record n) hp",
        f"  exact checked_at {lo} good allChecked n hs he",
        "",
        "run_cmd do",
        "  for ax in ← Lean.collectAxioms ``classified do",
        "    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do",
        '      throwError "unexpected axiom in original M=12 transport: {ax}"',
        "",
        f"end {name}",
        "end QatlibOpenQuestions.MUB6.TaoM12",
        "",
    ]
    return "\n".join(lines)


def all_ranges(data, output):
    """Emit eight actual modules, one full-domain consumer, and their byte-level manifest."""
    output.mkdir(parents=True, exist_ok=True)
    intervals = [(i, i + ORDER // 8) for i in range(0, ORDER, ORDER // 8)]
    files = {}
    names = []
    for i, (lo, hi) in enumerate(intervals):
        filename = f"TaoM12OriginalRange{i}.lean"
        text = shard(data, lo, hi, 256)
        (output / filename).write_text(text)
        files[filename] = hashlib.sha256(text.encode()).hexdigest()
        names.append(f"QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12OriginalRange{i}")
    lines = [
        "module",
        "",
        *["public import " + k for k in names],
        "import Lean.Util.CollectAxioms",
        "",
        "/-!",
        "# Complete classification of all original M=12 Tao boxes",
        "",
        "oq_supports: mub6",
        "-/",
        "",
        "public section",
        "",
        "namespace QatlibOpenQuestions.MUB6.TaoM12",
        "",
        "theorem all_originals (n : Fin 248832) (hp : survivingParent n.val = true) :",
        "    (∃ k : Fin 24240, retainedId k = n.val) ∨",
        "      ∃ j : Fin 747, ∃ c : Fin 6, ∃ p : Fin 5 ≃ Fin 5, ∃ neg : Bool, ∃ w : Fin 5 → ℤ,",
        "        OriginalMatch n.val c j p neg w := by",
    ]

    def split(first, after, indent):
        if after == first + 1:
            lo, hi = intervals[first]
            lines.append(
                indent
                + f"exact Range{lo}to{hi}.classified n.val (by omega) (by omega) hp"
            )
            return
        middle = (first + after) // 2
        lines.append(indent + f"by_cases h{middle} : n.val < {intervals[middle][0]}")
        for a, b in ((first, middle), (middle, after)):
            lines.append(indent + "·")
            split(a, b, indent + "  ")

    split(0, len(intervals), "  ")
    lines.extend(
        [
            "",
            "run_cmd do",
            "  for ax in ← Lean.collectAxioms ``all_originals do",
            '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom: {ax}"',
            "",
            "end QatlibOpenQuestions.MUB6.TaoM12",
            "",
        ]
    )
    text = "\n".join(lines)
    path = output / "TaoM12AllOriginals.lean"
    path.write_text(text)
    files[path.name] = hashlib.sha256(text.encode()).hexdigest()
    return {"source_count": ORDER, "ranges": intervals, "files_sha256": files}


def physical_sources(path, output):
    """Reuse the retained producer bytes; associate every genuine finitely indexed witness with its checked cell."""
    import gzip

    from compact_sieve import lean_group

    level = profile_level(path)
    records = json.loads(gzip.decompress(path.read_bytes()))
    count = len(level["profiles"])
    output.mkdir(parents=True, exist_ok=True)
    source = lean_group(records, 12, 0, count)
    (output / "TaoM12CheckedTemplates.lean").write_text(source)
    lines = [
        "module",
        "",
        "public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12Transport",
        "public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12CheckedTemplates",
        "public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoBoxProfiles",
        "import Lean.Util.CollectAxioms",
        "",
        "/-!",
        "# Actual M=12 physical column certificates",
        "",
        "oq_supports: mub6",
        "-/",
        "",
        "@[expose] public section",
        "set_option autoImplicit false",
        "set_option warningAsError true",
        "set_option maxRecDepth 10000",
        "set_option maxHeartbeats 1000000",
        "",
        "namespace QatlibOpenQuestions.MUB6.TaoM12",
        "",
        "open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover",
        "open TaoPhaseGrid TaoPhaseGrid.Profiles12_0_747",
        "",
        "/-- The certificate carries the actual local test along with its cell data. -/",
        "abbrev CertifiedProfile := {c : QuadraticCell // c.linearCheck = true ∨ c.check = true}",
        "",
        "/-- The 747 original producers and their proved certificates in source profile order. -/",
        "def certificates : Array (Array CertifiedProfile) := #[",
    ]
    chunks = []
    for a in range(0, count, 12):
        chunks.append(
            "  #["
            + ", ".join(f"⟨cell{i}, cell{i}_ok⟩" for i in range(a, min(a + 12, count)))
            + "]"
        )
    lines += [
        ",\n".join(chunks) + "]",
        "",
        "/-- Read a certified cell by the public 747-element profile index. -/",
        "def certifiedProfile (j : Fin 747) : CertifiedProfile :=",
        "  (certificates.getD (j.val/12) #[]).getD (j.val%12) ⟨cell0, cell0_ok⟩",
        "",
        "private def agrees (i : Nat) : Bool :=",
        "  let j := Fin.ofNat 747 i",
        "  let c := (certifiedProfile j).1",
        "  (c.level == 12) && decide (∀ k : Fin 5, c.digits k = profileDigit j k)",
        "",
    ]
    names = []
    for lo in range(0, count, 48):
        size = min(48, count - lo)
        name = f"agree{lo}"
        names.append((name, size))
        lines += [
            f"private theorem {name} : checkRange {lo} agrees {size} = true := by decide +kernel",
            "",
        ]

    def join(first, after):
        if first + 1 == after:
            return names[first][0]
        k = (first + after) // 2
        a = first * 48
        b = k * 48
        c = min(after * 48, count)
        return f"(checked_append {a} agrees {b - a} {c - b}\n    {join(first, k)} {join(k, after)})"

    lines += [
        "private theorem allAgree : checkRange 0 agrees 747 = true :=",
        "  " + join(0, len(names)),
        "",
        "/-- Every certificate has the right level and exactly the five digits used in the finite transport. -/",
        "theorem profileAgrees (j : Fin 747) : (certifiedProfile j).1.level = 12 ∧",
        "    ∀ i : Fin 5, (certifiedProfile j).1.digits i = profileDigit j i := by",
        "  have h := checked_at 0 agrees (len := 747) allAgree j.val (Nat.zero_le _) (by omega)",
        "  have hi : Fin.ofNat 747 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)",
        "  simpa [agrees, hi] using h",
        "",
        "/-- On every angle of a genuinely matched original closed box, the selected column is excluded. -/",
        "theorem original_physical {n : Nat} {j : Fin 747} {c : Fin 6} {p : Fin 5 ≃ Fin 5}",
        "    {neg : Bool} {w : Fin 5 → ℤ} (h : OriginalMatch n c j p neg w) :",
        "    TaoBoxes.Excluded (fun i => TaoBoxes.middle 12 (inputDigit n i) - (sourceExponent c i : ℝ)/3)",
        "      (1/(2*(12 : ℝ))) := by",
        "  obtain ⟨hl, hd⟩ := profileAgrees j",
        "  have hmatch : TaoBoxes.Matches (certifiedProfile j).1.level (inputDigit n) (sourceExponent c)",
        "      (certifiedProfile j).1.digits p neg w := by",
        "    rw [hl, funext hd]",
        "    exact h",
        "  have physical := TaoBoxes.original_of_matches (certifiedProfile j).1 (by omega)",
        "    (certifiedProfile j).2 (inputDigit n) (sourceExponent c) p neg w hmatch",
        "  simpa only [hl, Nat.cast_ofNat] using physical",
        "",
        "/-- Any checked original-index domain yields a physical cover using the same published retained array. -/",
        "theorem physical_of_classification {n : Nat} (h : (∃ k : Fin 24240, retainedId k = n) ∨",
        "    ∃ j : Fin 747, ∃ c : Fin 6, ∃ p : Fin 5 ≃ Fin 5, ∃ neg : Bool, ∃ w : Fin 5 → ℤ,",
        "      OriginalMatch n c j p neg w) :",
        "    (∃ k : Fin 24240, retainedId k = n) ∨ ∃ c : Fin 6,",
        "      TaoBoxes.Excluded (fun i => TaoBoxes.middle 12 (inputDigit n i) - (sourceExponent c i : ℝ)/3)",
        "        (1/(2*(12 : ℝ))) := by",
        "  rcases h with hk | ⟨j, c, p, neg, w, hm⟩",
        "  · exact Or.inl hk",
        "  · exact Or.inr ⟨c, original_physical hm⟩",
        "",
        "run_cmd do",
        "  for ax in ← Lean.collectAxioms ``physical_of_classification do",
        '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom: {ax}"',
        "",
        "end QatlibOpenQuestions.MUB6.TaoM12",
        "",
    ]
    (output / "TaoM12PhysicalProfiles.lean").write_text("\n".join(lines))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("archive", type=Path)
    sub = cli.add_subparsers(dest="mode", required=True)
    d = sub.add_parser("data")
    d.add_argument("output", type=Path)
    d = sub.add_parser("shard")
    d.add_argument("lo", type=int)
    d.add_argument("hi", type=int)
    d.add_argument("output", type=Path)
    d.add_argument("--step", type=int, default=256)
    d = sub.add_parser("full")
    d.add_argument("output", type=Path)
    d.add_argument("manifest", type=Path)
    d = sub.add_parser("physical")
    d.add_argument("output", type=Path)
    args = cli.parse_args()
    data = read(args.archive)
    if args.mode == "physical":
        physical_sources(DEFAULT_PROFILES, args.output)
        raise SystemExit
    if args.mode == "full":
        args.manifest.write_text(
            json.dumps(all_ranges(data, args.output), indent=2) + "\n"
        )
        raise SystemExit
    args.output.write_text(
        base(data, profile_level(DEFAULT_PROFILES)["profiles"])
        if args.mode == "data"
        else shard(data, args.lo, args.hi, args.step)
    )
