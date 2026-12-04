"""Export the original parameter map for each member of a checked Fourier group."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from check_atlas_tangent_norms import read_atlas
from check_seed_atlas_cap_rows import decode_dyadic
from export_fourier_seed_enclosures import rational, vector, WITNESS_SHA, NOTES, PACKAGE


def render(group, rows, atlas):
    """Render four complete original charts in the same order as the rational enclosure checks."""
    name = f"Group{group:02d}"
    lines=[
        "import MUB6Joint.Mixed.SourceRow",
        f"import {PACKAGE}.FourierSeedEnclosures.{name}",
        "import Lean.Util.CollectAxioms", "", "set_option autoImplicit false",
        "set_option warningAsError true", "set_option maxRecDepth 32000",
        f"namespace MUB6Joint.MixedFourier.ChartRows.{name}",
        "open QatlibOpenQuestions.MUB6.FourierSeedReuse", "",
    ]
    for row in rows:
        i=row["index"]
        data=atlas[i]
        if (len(data["theta0"]),len(data["Mth"]))!=(4,16) or data["o"] not in [-1,1]:
            raise ValueError(f"Bad chart shape at source index {i}")
        matrix = [rational(decode_dyadic(x)) for x in data["Mth"]]
        theta=[rational(decode_dyadic(x)) for x in data["theta0"]]
        lines.extend([
            f"private def frame{i} : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of " +
            vector(vector(matrix[k:k+4]) for k in range(0,16,4)), "",
            f"/-- Original dyadic parameter map and orientation for published seed {i}. -/",
            f"def row{i} : SourceRow where",
            f"  entry := ({i}, ⟨{name}.seed{i}, {name}.seed{i}_checked⟩)",
            f"  theta := {vector(theta)}",
            f"  frame := frame{i}",
            f"  orient := {data['o']}", "  det_ne_zero := by",
            f"    rw [Matrix.det_succ_row_zero (n := 3) frame{i}]",
            "    simp only [Fin.sum_univ_four, Matrix.det_fin_three]",
            "    decide +kernel","",
        ])
    lines.extend([
        "/-- The source charts in the same order as the enclosure checks. -/",
        "def rows : List SourceRow := ["+", ".join("row"+str(r["index"]) for r in rows)+"]","",
        "/-- The chart entries have exactly the published identifiers and checked phase witnesses. -/",
        f"theorem same_entries : rows.map SourceRow.entry = {name}.records := rfl","",
        "run_cmd do",
        "  for decl in #["+", ".join("``row"+str(r["index"]) for r in rows)+", ``same_entries] do",
        "    for ax in ← Lean.collectAxioms decl do",
        "      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do",
        '        throwError "{decl} uses {ax}"',
        f"end MUB6Joint.MixedFourier.ChartRows.{name}", "",
    ])
    return "\n".join(lines)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--group",type=int,choices=range(25))
    args=parser.parse_args()
    data=gzip.decompress((NOTES/"fourier-seed-enclosures.json.gz").read_bytes())
    if hashlib.sha256(data).hexdigest() != WITNESS_SHA:
        raise ValueError("the released Fourier witness stream has a different SHA-256")
    checked=json.loads(data)
    if len(checked) != 97:
        raise ValueError("expected the 97 published Fourier witnesses")
    atlas=read_atlas()
    args.output.mkdir(parents=True,exist_ok=True)
    for start in range(0,len(checked),4):
        num=start//4
        if args.group is None or num==args.group:
            (args.output/f"Group{num:02}.lean").write_text(render(num,checked[start:start+4],atlas))
