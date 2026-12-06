"""Emit Lean physical-pair checks for pinned generic Stage C row witnesses.

Missing rows are conservatively filled with retained pairs, not credited as
checked. Only a complete graph may be used for a final Rows.All certificate.
"""
import argparse
import hashlib
import json
from pathlib import Path

from check_atlas_tangent_norms import EXPECTED_SHA256, UPSTREAM
from export_sc175_color_cover import lean_table
from export_sc175_pair_checks import join_proofs, search_tree
from export_seed1_stagec_pairs import ORDERED, UPPER, NAMESPACE, render, row_proof, piece_proof
from export_seed1_stagec_coloring import export_graph, PURSUIT


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_graph(numeric, seed, trace_sha256):
    records = {}
    labels = None
    data = {f: sha(numeric/f) for f in ("Data.lean", "T2Data.lean", "L2Data.lean")}
    for path in sorted(numeric.glob("PhysicalRow*.json")):
        record = json.loads(path.read_text())
        assert record["upstream"] == UPSTREAM and record["atlas_sha256"] == EXPECTED_SHA256
        assert record["seed"] == seed and record["trace_sha256"] == trace_sha256
        assert record["source_sha256"] == data and record["bits"] >= 64
        labels = record["label_count"] if labels is None else labels
        assert record["label_count"] == labels
        row = record["row"]
        i = row["index"]
        assert 0 <= i < labels and i not in records and path.name == f"PhysicalRow{i:04}.json"
        for typ in ("O", "U"):
            kept = row["retained"][typ]
            assert kept >= 0 and kept >> labels == 0 and kept & ((1 << i)-1) == 0
            hints = {int(j): k for j, k in row["joint_hints"][typ].items()}
            assert all(i < j < labels and not (kept >> j & 1) and 0 <= k < (1 << 140)
                       for j, k in hints.items())
            stats = row["stats"]
            assert stats.get("kept"+typ, 0) == kept.bit_count()
            assert stats.get("joint"+typ, 0) == len(hints)
            assert stats.get("direct"+typ, 0) + len(hints) + kept.bit_count() == labels-i
        records[i] = row
    if labels is None or not 0 < labels:
        raise ValueError("no row witness files")
    # A partial input does not exclude an unprocessed upper-triangular pair.
    graphs = {typ: [(1 << labels)-1 for _ in range(labels)] for typ in ("O", "U")}
    for i, row in records.items():
        for typ, graph in graphs.items():
            kept = row["retained"][typ]
            for j in range(i, labels):
                if not (kept >> j & 1):
                    graph[i] &= ~(1 << j)
                    graph[j] &= ~(1 << i)
    for graph in graphs.values():
        assert all((graph[i] >> j & 1) == (graph[j] >> i & 1)
                   for i in range(labels) for j in range(i, labels))
    return records, graphs, labels, data


def physical_input(numeric, n, namespace):
    base = (numeric/"Data.lean").read_text()
    base = "def cfg :" + base.split("def cfg :", 1)[1].split("def T1_0 :", 1)[0]
    tangent = (numeric/"T2Data.lean").read_text()
    tangent = "def tcfg2 :" + tangent.split("def tcfg2 :", 1)[1].split("\nend ", 1)[0]
    labels = (numeric/"L2Data.lean").read_text()
    labels = "def labs2 : List Lab :=" + labels.split("def labs2 : List Lab :=", 1)[1].split("theorem labs2OK", 1)[0]
    if labels.count("⟨") != n:
        raise ValueError("label data and original row indices differ")
    return render([UPPER+".Decision"], base+tangent+"\n\n"+labels).replace(NAMESPACE, namespace)


def generate(numeric, output, seed, trace_sha256, color=False, segments_per_file=0):
    records, graphs, n, data = load_graph(numeric, seed, trace_sha256)
    if segments_per_file < 0:
        raise ValueError("segments_per_file must be nonnegative")
    if color and len(records) != n:
        raise ValueError("color assembly requires every original physical row")
    witnesses = {str(i):sha(numeric/f"PhysicalRow{i:04}.json") for i in records}
    manifest_path = output/"physical-graph-manifest.json"
    if manifest_path.exists():
        prior = json.loads(manifest_path.read_text())
        if (prior["seed"], prior["trace_sha256"], prior["source_sha256"], prior["rows"],
                prior["witness_sha256"]) != (seed, trace_sha256, data, sorted(records), witnesses):
            raise ValueError("use a fresh output root for a different row set or input")
        if prior.get("segments_per_file",0) != segments_per_file:
            raise ValueError("use a fresh output root for a different row segmentation")
        if "color" in prior and not color:
            raise ValueError("preserve the existing color assembly flag")
    prefix = f"KernelAtlas.Seed{seed}Check.PhysicalPairs"
    namespace = "NoFourMUBs."+prefix
    dest = output / prefix.replace(".", "/")
    rows = dest/"Rows"
    rows.mkdir(parents=True, exist_ok=True)

    def emit(path, imports, body):
        path.write_text(render(imports, body).replace(NAMESPACE, namespace))

    (dest/"Input.lean").write_text(physical_input(numeric, n, namespace))
    emit(dest/"Graph.lean", [], lean_table("orth", graphs["O"])+lean_table("cross", graphs["U"]))
    template = (ORDERED/"OrderedRows.lean").read_text()
    template = template.replace("import KernelAtlas.SC175Replay.EdgeTables\nimport KernelAtlas.X.SC175.RowValues\n",
                                f"import {prefix}.Input\nimport {prefix}.Graph\n")
    template = template.replace("NoFourMUBs."+UPPER, namespace)
    template = template.replace("open NoFourMUBs.KernelAtlas\n",
                                f"open NoFourMUBs.KernelAtlas\nopen NoFourMUBs.{UPPER} (decision)\n")
    template = template.replace("labs2 oR2 uR2", "labs2 orth cross").replace("408", str(n))
    start = template.index("/-- Combine bounded kernel decisions")
    end = template.index("/-- Every ordered pair", start)
    template = template[:start] + """def segment (f : Nat → Bool) (start count : Nat) : Prop :=
  allNat count (fun k => f (start+k)) = true

instance (f : Nat → Bool) (start count : Nat) : Decidable (segment f start count) :=
  inferInstanceAs (Decidable (allNat count (fun k => f (start+k)) = true))

theorem append_segment {f : Nat → Bool} {start a b : Nat}
    (left : segment f start a) (right : segment f (start+a) b) :
    segment f start (a+b) := by
  change allNat (a+b) (fun k => f (start+k)) = true
  apply allNat_intro
  intro k hk
  by_cases first : k < a
  · exact allNat_spec left k first
  · have bound : k-a < b := by omega
    have hit := allNat_spec right (k-a) bound
    rwa [show start+a+(k-a) = start+k by omega] at hit

""" + template[end:]
    (dest/"OrderedRows.lean").write_text(template)
    for i, row in records.items():
        hints = [[(int(j), hex(k)) for j,k in sorted(row["joint_hints"][t].items(),
                                                     key=lambda x: int(x[0]))] for t in ("O","U")]
        if not segments_per_file:
            emit(rows/f"Row{i:03}.lean", [prefix+".OrderedRows"], row_proof(i, n, *hints))
            continue
        tag = f"Row{i:03}"
        mod = prefix+".Rows."+tag
        sub = rows/tag
        sub.mkdir(exist_ok=True)
        hint_defs = []
        for name, entries in zip(("oHint","uHint"), hints):
            arg = "j" if entries else "_"
            hint_defs.append(f"def {name} ({arg} : Nat) : Nat := " +
                             search_tree([(j,int(k,16)) for j,k in entries]))
        emit(sub/"Hints.lean", [prefix+".OrderedRows"], f"namespace {tag}\n"+"\n".join(hint_defs)+f"\nend {tag}")
        intervals = [(k,min(n-i-k,16)) for k in range(0,n-i,16)]
        imports = []
        for start in range(0,len(intervals),segments_per_file):
            name = f"Part{start:03}"
            imports.append(mod+"."+name)
            assertions = []
            for k,length in intervals[start:start+segments_per_file]:
                assertions.append(f"""theorem pass{k:03} :
    segment (fun k => checkPair {i} oHint uHint ({i}+k)) {k} {length} := by
  decide +kernel
""")
            emit(sub/(name+".lean"), [mod+".Hints"], f"namespace {tag}\n"+"\n".join(assertions)+f"\nend {tag}")
        combine = piece_proof(0,[length for _,length in intervals])
        emit(rows/(tag+".lean"), imports, f"""namespace {tag}
theorem checked : Rows {i} {i+1} := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using {combine}
end {tag}""")
    complete = len(records) == n
    if complete:
        blocks = []
        for lo in range(0, n, 24):
            hi = min(lo+24, n)
            block = f"Block{lo:03}"
            names = [f"Row{i:03}" for i in range(lo, hi)]
            emit(rows/f"{block}.lean", [prefix+".Rows."+name for name in names],
                 f"theorem {block}.checked : Rows {lo} {hi} := {join_proofs([name+'.checked' for name in names])}")
            blocks.append(block)
        q = chr(96)*2
        emit(rows/"All.lean", [prefix+".Rows."+name for name in blocks]+["Lean.Util.CollectAxioms"],
             f"""theorem all_pairs : Rows 0 {n} := {join_proofs([block+'.checked' for block in blocks])}
#print axioms all_pairs
run_cmd do
  for ax in ← Lean.collectAxioms {q}all_pairs do
    unless #[{q}propext, {q}Classical.choice, {q}Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
""")
    manifest = {"seed":seed, "trace_sha256":trace_sha256, "source_sha256": data,
                "label_count": n, "rows": sorted(records), "complete":complete,
                "segments_per_file": segments_per_file,
                "graph": {t: [hex(x) for x in v] for t,v in graphs.items()},
                "witness_sha256": witnesses}
    if color:
        color_prefix = f"KernelAtlas.Seed{seed}Check.PhysicalColor"
        manifest["color"] = export_graph(output, graphs["O"], graphs["U"], color_prefix)
        # The generated physical graph tables and color tables are byte-equal
        # on their source values. Bind the actual propositions, not just hashes.
        stage_path = (PURSUIT / "formalization/seed1-physical-20261205/"
                      "sc175-upper-shared-geometry/KernelAtlas/Seed1Check/PhysicalPairs/Stage.lean")
        stage = stage_path.read_text().replace("KernelAtlas.Seed1Check", f"KernelAtlas.Seed{seed}Check")
        stage = stage.replace("783", str(n)).replace("(orth cross no_two_six)", "(no_two_six)")
        stage = stage.replace("private theorem label_count",
            f"private theorem orth_eq : orth = NoFourMUBs.{color_prefix}.orth := rfl\n"
            f"private theorem cross_eq : cross = NoFourMUBs.{color_prefix}.cross := rfl\n\n"
            "private theorem label_count")
        stage = stage.replace("  apply no_two_six", "  rw [orth_eq] at orthA orthB\n"
                              "  rw [cross_eq] at crossAB\n  apply no_two_six")
        (dest/"Stage.lean").write_text(stage)
    manifest_path.write_text(json.dumps(manifest,indent=2)+"\n")
    return manifest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("numeric", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--trace-sha256", required=True)
    parser.add_argument("--color", action="store_true", help="assemble ranked color and Stage sources for a complete graph")
    parser.add_argument("--segments-per-file", type=int, default=0, help="split row proof into groups of 16-pair segments; 0 keeps original monolithic row")
    args = parser.parse_args()
    result = generate(args.numeric, args.output, args.seed, args.trace_sha256, args.color, args.segments_per_file)
    print("Generated",len(result["rows"]),"rows of",result["label_count"],"complete:",result["complete"])
