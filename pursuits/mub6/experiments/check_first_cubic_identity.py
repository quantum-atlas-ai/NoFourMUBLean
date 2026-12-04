#!/usr/bin/env python3
"""Compare seed-zero physical-phase and released cubic polynomials at a unisolvent grid."""
from ast import literal_eval
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import argparse
import json
import re


def array(source, name):
    start = re.search(rf"^def {name} :", source, flags=re.MULTILINE).start()
    bracket = source.index("![", start)
    depth = 0
    for pos, character in enumerate(source[bracket + 1:], bracket + 1):
        if character == "[":
            depth += 1
        if character == "]":
            depth -= 1
            if depth == 0:
                return literal_eval(source[bracket:pos + 1].replace("!", ""))
    raise ValueError(f"Unterminated integer array {name}")


def scalar(source, name):
    match = re.search(rf"^def {name} : ℤ := (\d+)(?:\^(\d+))?$", source, flags=re.MULTILINE)
    if not match:
        raise ValueError(f"Missing simple integer scalar {name}")
    return int(match[1]) ** (int(match[2]) if match[2] else 1)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def inner(xs, ys):
    return sum(x * y for x, y in zip(xs, ys, strict=True))


def check_shape(tensor, dimensions):
    if not dimensions:
        check(type(tensor) is int, "noninteger table entry")
        return
    check(isinstance(tensor, list) and len(tensor) == dimensions[0], f"bad shape {dimensions}")
    for row in tensor:
        check_shape(row, dimensions[1:])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="root of the QatlibOpenQuestions MUB6 research checkout")
    root = parser.parse_args().repo / "QatlibOpenQuestions/OpenQuestions/MUB6"
    names = ["ForcedCompletionData", "FirstTangentData", "QuadraticResidualData",
             "InverseProposalData", "FirstCubicData", "RowPairs"]
    paths = {name: root / f"SeedAtlas{name}.lean" for name in names}
    sources = {name: path.read_text() for name, path in paths.items()}
    re_part = array(sources["ForcedCompletionData"], "centerRe")
    im_part = array(sources["ForcedCompletionData"], "centerIm")
    velocity = array(sources["FirstTangentData"], "uRaw")
    acceleration = array(sources["QuadraticResidualData"], "hNum")
    inverse = array(sources["InverseProposalData"], "wNum")
    tensor = array(sources["FirstCubicData"], "numerator")
    for data, shape in [(re_part, (6, 6)), (im_part, (6, 6)), (velocity, (6, 6, 4)),
                        (acceleration, (6, 6, 16)), (inverse, (21, 30)), (tensor, (21, 64))]:
        check_shape(data, shape)
    row_pairs = list(combinations(range(6), 2))
    check(array(sources["RowPairs"], "rows") == row_pairs, "source row-pair order changed")
    check("def rowIndex (i : Fin 30) : P := ⟨i.val%15" in sources["RowPairs"], "rowIndex changed")
    check("if i.val < (15:ℕ) then false else true" in sources["RowPairs"], "source channel order changed")
    frame_scale = scalar(sources["FirstTangentData"], "uDen")
    inverse_scale = scalar(sources["InverseProposalData"], "wScale")
    tensor_scale = scalar(sources["FirstCubicData"], "scale")
    check(216 * tensor_scale == 2**62 * frame_scale**3 * inverse_scale, "combined scale mismatch")
    rows = []
    for s, t in row_pairs:
        terms = []
        for k in range(6):
            re_weight = re_part[s][k] * re_part[t][k] + im_part[s][k] * im_part[t][k]
            im_weight = im_part[s][k] * re_part[t][k] - re_part[s][k] * im_part[t][k]
            u = [a - b for a, b in zip(velocity[s][k], velocity[t][k], strict=True)]
            h = [a - b for a, b in zip(acceleration[s][k], acceleration[t][k], strict=True)]
            terms.append((re_weight, im_weight, u, h))
        rows.append(terms)
    # Each channel is a real polynomial of degree at most three in each parameter.
    # Four distinct points in each of four coordinates determine such a polynomial.
    grid_size = 0
    comparisons = 0
    for direction in product(range(4), repeat=4):
        dyad = [a*b for a, b in product(direction, repeat=2)]
        cube = [a*b*c for a, b, c in product(direction, repeat=3)]
        real_parts = []
        imaginary_parts = []
        for terms in rows:
            real_total = imaginary_total = 0
            for re_weight, im_weight, u, h in terms:
                speed, accel = inner(u, direction), inner(h, dyad)
                # Third derivative at zero of exp(i*(speed*t + accel*t^2/2)).
                real, imag = -3 * speed * accel * frame_scale, -speed**3
                real_total += re_weight * real - im_weight * imag
                imaginary_total += re_weight * imag + im_weight * real
            real_parts.append(real_total)
            imaginary_parts.append(imaginary_total)
        for component, (w, table) in enumerate(zip(inverse, tensor, strict=True)):
            check(inner(w, real_parts + imaginary_parts) == 216 * inner(table, cube),
                  f"mismatch at direction {direction}, component {component}")
            comparisons += 1
        grid_size += 1
    print(json.dumps({"grid": "[0,1,2,3]^4", "directions": grid_size, "comparisons": comparisons,
                      "status": "pass (integer polynomial identity)", "sha256": {
                          path.name: sha256(path.read_bytes()).hexdigest() for path in paths.values()}},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
