"""Generate the kernel checks for all 6270 terminal Tao bins and their source radii."""

import argparse
import hashlib
import json
from pathlib import Path


def midpoint(point):
    if len(point) != 5 or any(not 0 <= digit < 96 for digit in point):
        raise ValueError("invalid five-phase bin")
    return sum((2 * digit + 1) * 192**i for i, digit in enumerate(point))


def source_clusters(path):
    graph = json.loads(Path(__file__).with_name("graph.json").read_text())
    raw = path.read_bytes()
    level = graph["levels"][-1]
    if hashlib.sha256(raw).hexdigest() != level["sha256"] or level["M"] != 96:
        raise ValueError("terminal bin order differs from the published Tao sieve")
    remaining = json.loads(raw)
    if len(remaining) != 6270 or len(set(map(tuple, remaining))) != len(remaining):
        raise ValueError("bad terminal bin list")
    clusters = []
    for i, center in enumerate(graph["centres"]):
        if center != remaining[0]:
            raise ValueError(f"incorrect centre for label {i}")
        bins, rest, maximum = [], [], 0
        for point in remaining:
            delta = [(x - y + 48) % 96 - 48 for x, y in zip(point, center)]
            score = 6 * sum(d*d for d in delta) - sum(delta)**2
            if 10000 * score <= 9 * 6 * 96**2:
                bins.append(midpoint(point))
                maximum = max(maximum, score)
            else:
                rest.append(point)
        if len(bins) != graph["bin_counts"][i] or maximum != graph["maximum_numerators"][i]:
            raise ValueError(f"cluster {i} disagrees with the source")
        remaining = rest
        clusters.append((center, bins))
    if remaining or len(clusters) != 155:
        raise ValueError("incomplete assignment")
    return clusters


def render(clusters, physical=False):
    lines = [
        "module", "", "public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoTerminalGeometry",
        "import Lean.Util.CollectAxioms", "", "@[expose] public section",
        "set_option autoImplicit false", "set_option warningAsError true",
        "namespace QatlibOpenQuestions.MUB6.TaoTerminal", "namespace Published", "",
    ]
    names = []
    for i, (center, bins) in enumerate(clusters):
        name = f"label{i:03}"
        names.append(name)
        lines += [f"def {name} : Cluster where", f"  index := {i}", f"  center := {midpoint(center)}",
                  "  bins := [" + ", ".join(map(str, bins)) + "]",
                  f"theorem {name}_ok : {name}.check = true := by decide +kernel", ""]
    chunks = []
    for i in range(0, len(names), 16):
        names_i = names[i:i+16]
        part = f"group{i//16}"
        chunks.append(part)
        lines += [f"def {part} : List Cluster := [" + ", ".join(names_i) + "]",
                  f"theorem {part}_ok : {part}.all Cluster.check = true := by",
                  f"  simp [{part}, " + ", ".join(n+"_ok" for n in names_i) + "]", ""]
    lines += ["def groups : List (List Cluster) := [" + ", ".join(chunks) + "]",
              "theorem all_clusters : groups.flatten.all Cluster.check = true := by",
              "  simp [groups, " + ", ".join(p+"_ok" for p in chunks) + "]",
              "set_option maxRecDepth 15000 in",
              "theorem total : (groups.flatten.flatMap Cluster.bins).length = 6270 := by decide +kernel",
              "theorem assigned (c : Cluster) (hc : c ∈ groups.flatten) (u : ℕ) (hu : u ∈ c.bins) :",
              "    ∃ (h : Fin 6 → ℝ) (k : Fin 6 → ℤ) (μ : ℝ),",
              "      (∀ i, StageCTerminal.phase u i - StageCTerminal.phase c.center i = h i + (k i : ℝ) + μ) ∧",
              "      (∑ i, h i = 0) ∧ Real.sqrt (∑ i, (h i)^2) + Real.sqrt (29/6) / 192 ≤",
              "        Qatlib.MUB.TaoGraph.actualLabelRadius c.index :=",

              "  c.wrap (List.all_eq_true.mp all_clusters _ hc) u hu",
              "run_cmd", "  for ax in (← Lean.collectAxioms ``assigned) do",
              "    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do",
              '      throwError "unexpected axiom in the actual Tao terminal labels: {ax}"',
              "end Published", "end QatlibOpenQuestions.MUB6.TaoTerminal", ""]
    if physical:
        lines.insert(3, "public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoTerminalMembership")
        at = lines.index("end Published")
        lines[at:at] = [
            "open TaoLinearEdge",
            "set_option maxRecDepth 5000 in",
            "theorem all_centres : groups.flatten.all sameCentre = true := by decide +kernel",
            "theorem real_member (c : Cluster) (hc : c ∈ groups.flatten) (u : ℕ) (hu : u ∈ c.bins)",
            "    (g : ℂ) (hg : ‖g‖ = 1) (d : Fin 6 → ℝ) (hd : (∑ i, d i^2) ≤ (29/6 : ℝ)/192^2) :",
            "    InPublishedLabel c.index (fun i => g * phasor (StageCTerminal.phase u i + d i)) :=",
            "  retained_mem c (List.all_eq_true.mp all_clusters _ hc) (List.all_eq_true.mp all_centres _ hc)",
            "    u hu g hg d hd",
            "run_cmd", "  for ax in (← Lean.collectAxioms ``real_member) do",
            "    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do",
            '      throwError "unexpected axiom in continuous Tao terminal bin membership: {ax}"',
        ]
    return "\n".join(lines)


def emit(path, physical=False):
    return render(source_clusters(path), physical)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("bins", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--physical", action="store_true", help="also check the graph centres and continuous vector membership")
    args = p.parse_args()
    args.output.write_text(emit(args.bins, args.physical))
