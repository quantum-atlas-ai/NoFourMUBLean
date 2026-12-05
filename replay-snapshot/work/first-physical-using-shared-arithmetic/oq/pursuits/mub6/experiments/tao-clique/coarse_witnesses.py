"""Regenerate the first-level Tao rejection witnesses and check the published retained-list digest."""

import argparse
import hashlib
import itertools
import json
from pathlib import Path


def witnesses():
    # Row exponents for the five free phases. The semantic consumer reads the
    # existing Lean Tao matrix independently and verifies every witness again.
    exponents = ((0, 0, 1, 1, 2, 2), (0, 1, 0, 2, 2, 1), (0, 1, 2, 0, 1, 2),
                 (0, 2, 2, 1, 0, 1), (0, 2, 1, 2, 1, 0))
    real = (866, 0, -866, -866, 0, 866)
    imag = (500, 1000, 500, -500, -1000, -500)
    rejected, retained = [], []
    for rank, box in enumerate(itertools.product(range(6), repeat=5)):
        for col in range(6):
            digits = [(box[r] - 2 * exponents[r][col]) % 6 for r in range(5)]
            x = 1000 + sum(real[digit] for digit in digits)
            y = sum(imag[digit] for digit in digits)
            if x*x + y*y >= 5080**2:
                rejected.append((rank, col))
                break
        else:
            retained.append(box)
    published = json.loads(Path(__file__).with_name("graph.json").read_text())["levels"][0]
    digest = hashlib.sha256(json.dumps(retained, separators=(",", ":")).encode()).hexdigest()
    if published != {"M": 6, "tested": 7776, "kept": len(retained), "sha256": digest}:
        raise ValueError("retained-bin order or membership differs from the published run")
    return rejected


def lean_data(rejected):
    rows = [", ".join(f"({rank}, {col})" for rank, col in rejected[i:i+8])
            for i in range(0, len(rejected), 8)]
    return ("module\n\n/-! First-level rejected bin ranks and witness columns, from "
            "coarse_witnesses.py.\noq_supports: mub6\n-/\n\n@[expose] public section\n"
            "namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid\n\n"
            "def coarseWitnesses : List (Nat × Fin 6) := [\n  "
            + ",\n  ".join(rows) + "]\n\nend QatlibOpenQuestions.MUB6.TaoPhaseGrid\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    witnesses_list = witnesses()
    parser.parse_args().output.write_text(lean_data(witnesses_list))
    print(f"{len(witnesses_list)} rejected boxes, 7512 retained boxes match the original SHA-256")
