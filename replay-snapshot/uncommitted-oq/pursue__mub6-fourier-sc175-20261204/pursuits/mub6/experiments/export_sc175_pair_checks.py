"""Generate independently buildable physical edge rows for the original SC175 graph."""

import argparse
import hashlib
from pathlib import Path
import re
import shutil

from export_sc175_color_cover import decode_graph, row_declarations


LABELS = 408
WORD_BITS = 144
LIMB_BITS = 65536
HINTS_SHA = "dfb312e6466266b95cc7b2488725130217c9f0dcc40adda328c5ab8af393cda3"
SOURCE = Path("kernel_atlas/lean/KernelAtlas/X/SC175")
MODULE = "KernelAtlas.X.SC175"
NAMESPACE = "NoFourMUBs.KernelAtlas.X.SC175.SparseEdges"
HELPER = Path(__file__).resolve().parents[1] / "sources/no-four-mubs/sc175/SparseEdges.lean"
STAGE = HELPER.with_name("SparseStageC.lean")
KERNEL_PINS = {
    "Edges": "44dcf946907028c031e2622099944f7a70b22c43fc64ef83ea28db84e3d2ffe9",
    "StageCK": "a3c367e1c1443d3683ab94f271d8ecb3dbdaa99c355ba15232d8f567c6eeb68d",
    "Joint2K": "31772aa2eb5ef73c5b34860a3975dfb4a78d74a50bd766db432dd3b455a119fa",
    "Joint2S": "f2121ae8d67a04e76aa065af10dce34b16fa34207627c1747984749593be9458",
    "StageCK2B": "6e2f356a4debefd24d0fb4b3d51bf7d608e6932f3125f491379c05d6e257364d",
}


def edge_modules(source, output):
    """Move the exact edge predicates and Stage C constructor into separate import closures."""
    def pinned(name):
        path = source / (name + ".lean")
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() != KERNEL_PINS[name]:
            raise ValueError(f"unexpected source revision for {path}")
        return data.decode()

    edges = pinned("Edges")
    start = edges.index("/-- `(a − b) mod 192`")
    stop = edges.index("/-! ### Soundness -/")
    stage = pinned("StageCK")
    default = "def labD : Lab := ⟨0, 0, 0, 0, 0, 0⟩\n"
    if stage.count(default) != 1:
        raise ValueError("the original default label could not be moved")
    head = """import KernelAtlas.Labels
import KernelAtlas.Tables

/-! The original integer direct edge predicates and the default label. -/

namespace NoFourMUBs.KernelAtlas

"""
    direct = head + edges[start:stop] + default + "\nend NoFourMUBs.KernelAtlas\n"
    sound = (edges[:start] + edges[stop:]).replace(
        "import KernelAtlas.Labels\nimport KernelAtlas.Tables", "import KernelAtlas.EdgeCheckData"
    )
    legacy = pinned("StageCK2B")
    boundary = legacy.index("/-- **Stage C from the kernel checks**")
    stage_head = """import KernelAtlas.Joint2S
import NoFourMUBs.StageC.Assembly

/-! Construct the Stage C certificate using checked physical edges and a proved graph obstruction. -/

open Hadamard6 NoFourMUBs.StageC

namespace NoFourMUBs.KernelAtlas

"""
    modules = {
        "EdgeCheckData": direct,
        "Edges": sound,
        "StageCK": stage.replace(default, ""),
        "Joint2K": pinned("Joint2K").replace("import KernelAtlas.StageCK\n", "import KernelAtlas.EdgeCheckData\n"),
        "Joint2S": pinned("Joint2S").replace("import KernelAtlas.Joint2K\n",
                                            "import KernelAtlas.Joint2K\nimport KernelAtlas.StageCK\n"),
        "StageCFromChecks": stage_head + legacy[boundary:],
        "StageCK2B": legacy[:boundary].replace("import KernelAtlas.Joint2S\n", "import KernelAtlas.StageCFromChecks\n")
        + "end NoFourMUBs.KernelAtlas\n",
    }
    for name, contents in modules.items():
        (output / (name + ".lean")).write_text(contents)


def decode_hints(source, name, width, graph, count):
    """Recover the released row words and check their exact binary serialization."""
    match = re.search(
        rf"^noncomputable def {name} : List ℕ := unpackL {width} {LABELS} (.+)$", source, re.M
    )
    if match is None:
        raise ValueError(f"missing published hint table {name}")
    literal = match[1]
    limbs = re.findall(r"0x([0-9a-f]+)", literal)
    shape = "(Nat.lor " * (len(limbs) - 1) + "(v)" + "".join(
        f" (Nat.shiftLeft v {k * LIMB_BITS}))" for k in range(1, len(limbs))
    )
    if re.sub(r"0x[0-9a-f]+", "v", literal) != shape:
        raise ValueError(f"unexpected limb structure in {name}")
    digits = LIMB_BITS // 4
    if not limbs or any(len(limb) > digits for limb in limbs):
        raise ValueError(f"unexpected limb width in {name}")
    packed = int(limbs[-1] + "".join(limb.zfill(digits) for limb in reversed(limbs[:-1])), 16)
    word_mask = (1 << WORD_BITS) - 1
    row_mask = (1 << width) - 1
    rows = []
    remaining = packed
    for retained in graph:
        raw = remaining & row_mask
        words = {j: word for j in range(LABELS) if (word := (raw >> (WORD_BITS * j)) & word_mask)}
        if sum(word << (WORD_BITS * j) for j, word in words.items()) != raw:
            raise ValueError(f"unparsed bits in {name}")
        if any(retained & (1 << j) for j in words):
            raise ValueError(f"published {name} hint is on a retained edge")
        rows.append(words)
        remaining >>= width
    if remaining or sum(len(row) for row in rows) != count:
        raise ValueError(f"unexpected number of released {name} hints")
    return rows


def search_tree(entries):
    """Emit a bounded-depth lookup with zero as the published default."""
    if not entries:
        return "0"
    if len(entries) == 1:
        j, word = entries[0]
        return f"(if j = {j} then 0x{word:x} else 0)"
    mid = len(entries) // 2
    return f"(if j < {entries[mid][0]} then {search_tree(entries[:mid])} else {search_tree(entries[mid:])})"


def lean_file(imports, body):
    """Render one strict Lean module in the physical replay namespace."""
    header = "".join(f"import {name}\n" for name in imports)
    return header + f"""
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace {NAMESPACE}
open NoFourMUBs.KernelAtlas

{body}
end {NAMESPACE}
"""


def row_proof(i, orth, unbiased):
    """Check every pair on one original row in 16-neighbor chunks."""
    windows = [(lo, min(16, LABELS - lo)) for lo in range(0, LABELS, 16)]
    chunks = "[" + ", ".join(f"({lo}, {length})" for lo, length in windows) + "]"
    cases = " | ".join("rfl" for _ in windows)
    proofs = ", ".join(f"window{lo}" for lo, _ in windows)
    calculations = "\n\n".join(
        f"private theorem window{lo} : allNat {length} (fun d => checkPair {i} orth unbiased ({lo} + d)) = true :=\n"
        "  by decide +kernel" for lo, length in windows
    )
    o_arg = "j" if orth else "_"
    u_arg = "j" if unbiased else "_"
    return f"""namespace Row{i:03d}

private def orth ({o_arg} : Nat) : Nat := {search_tree(sorted(orth.items()))}
private def unbiased ({u_arg} : Nat) : Nat := {search_tree(sorted(unbiased.items()))}

{calculations}

/-- Both original physical edge tests succeed wherever required on label {i}. -/
theorem checked : Rows {i} {i + 1} := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges {chunks} (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with {cases}
  exacts [{proofs}]

end Row{i:03d}
"""


def join_proofs(names):
    """Join consecutive checked ranges with a balanced Lean expression."""
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f"(join {join_proofs(names[:mid])} {join_proofs(names[mid:])})"


def generate(project, destination):
    """Render the source rows, their aggregate, and the released Stage C consumer."""
    original = project / SOURCE
    raw = (original / "Hints2.lean").read_bytes()
    if hashlib.sha256(raw).hexdigest() != HINTS_SHA:
        raise ValueError("the SC175 hint source differs from the pinned release")
    rows_source, o_bits, u_bits = decode_graph((original / "Rows2.lean").read_bytes())
    source = raw.decode()
    orth = decode_hints(source, "HOr", 58747, o_bits, 8672)
    unbiased = decode_hints(source, "HUr", 58748, u_bits, 4372)
    target = destination / SOURCE
    rows = target / "PhysicalRows"
    rows.mkdir(parents=True)
    edge_modules(original.parents[1], target.parents[1])
    (target / "RowValues.lean").write_bytes(row_declarations(rows_source))
    (target / "Rows2.lean").write_text("""import KernelAtlas.X.SC175.L2Data
import KernelAtlas.StageCK2B
import KernelAtlas.X.SC175.RowValues
""")
    shutil.copyfile(HELPER.with_name("SparseEdgeChecks.lean"), target / "SparseEdgeChecks.lean")
    shutil.copyfile(HELPER, target / "SparseEdges.lean")
    shutil.copyfile(STAGE, target / "SparseStageC.lean")
    for i in range(LABELS):
        (rows / f"Row{i:03d}.lean").write_text(
            lean_file([MODULE + ".SparseEdgeChecks"], row_proof(i, orth[i], unbiased[i]))
        )
    groups = []
    for lo in range(0, LABELS, 24):
        hi = min(lo + 24, LABELS)
        name = f"Block{lo:03d}"
        groups.append(name)
        inputs = [f"Row{i:03d}" for i in range(lo, hi)]
        body = f"""/-- All original physical edge rows from label {lo} up to label {hi - 1}. -/
theorem {name}.checked : Rows {lo} {hi} :=
  {join_proofs([row + '.checked' for row in inputs])}
"""
        (rows / (name + ".lean")).write_text(lean_file([MODULE + ".PhysicalRows." + row for row in inputs], body))
    body = f"""/-- The complete original SC175 adjacency graph has valid physical edge witnesses. -/
theorem edges_checked : ∃ HO HU, edgesOK2 tab cfg pq t2cfg tq2 labs2 oR2 uR2 HO HU = true :=
  checked_tables {join_proofs([block + '.checked' for block in groups])}

#print axioms edges_checked
run_cmd do
  for ax in ← Lean.collectAxioms ``edges_checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
"""
    (rows / "All.lean").write_text(
        lean_file([*(MODULE + ".PhysicalRows." + block for block in groups), MODULE + ".SparseEdges", "Lean.Util.CollectAxioms"], body)
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="materialized Lean project for the pinned SC175 release")
    parser.add_argument("destination", type=Path, help="new destination for the generated source tree")
    args = parser.parse_args()
    args.destination.mkdir()
    generate(args.project, args.destination)
