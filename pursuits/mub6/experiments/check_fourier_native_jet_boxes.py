"""Check native phase-grid coefficient conventions against the established rational tensor boxes."""

import argparse
import json
import re
from hashlib import sha256
from itertools import combinations, product
from math import lcm
from pathlib import Path

import check_fourier_group00_quadratic as quad
import check_fourier_group00_tangent as source
from check_seed_atlas_cap_rows import ATLAS

root = source.REPO
receipt = source.PURSUIT / "notes/fourier-group00-native-jet-boxes.json"
old = json.loads(quad.RECEIPT.read_bytes())["seeds"]
row_data = json.loads(source.RECEIPT.read_bytes())["seeds"]
atlas = source.read_atlas()
box = root / "pursuits/mub6/formalization/joint/MUB6Joint/PilotBox"
frame_path = source.MUB6 / "SeedAtlasFrozenFrameData.lean"
basis_path = source.MUB6 / "SeedAtlasFrozenBasisData.lean"
frame_text = frame_path.read_text()
x_den = 36 * int(
    re.search(r"^def denominator : ℤ := (\d+)$", basis_path.read_text(), re.MULTILINE)[
        1
    ]
)
values = source.read_numbers(
    frame_text.split("def expanded : Fin 6 → Fin 6 → I → ℤ := ![", 1)[1].split(
        "\ndef xnum", 1
    )[0]
)
assert len(values) == 36 * 21
basis = [
    [[values[21 * (6 * i + j) + k] for j in range(6)] for i in range(6)]
    for k in range(21)
]
quadratic_text = (box / "QuadraticFrameData.lean").read_text()
q_dyad = 2 ** int(
    re.search(r"^def scale : ℤ := 2\^(\d+)$", quadratic_text, re.MULTILINE)[1]
)
published = (source.MUB6 / "FourierSeedEnclosures/Group00.lean").read_text()
labels = [
    "cubic_residual",
    "quartic_residual",
    "mixed_derivative",
    "normal_derivative",
    "quadratic_derivative",
]
common_projection = quad.WEIGHT_SCALE * quad.PROJECTION_SCALE


def rescale(rows, multiplier):
    return [[[k * multiplier for k in row] for row in col] for col in rows]


def combine(terms):
    common = lcm(*(entry[2] for entry in terms))
    merged = []
    for component in (0, 1):
        rows = [entry[component] for entry in terms]
        combined = []
        for by_term in zip(*rows, strict=True):
            combined.append(
                [
                    sum(
                        v * (common // entry[2])
                        for v, entry in zip(column, terms, strict=True)
                    )
                    for column in zip(*by_term, strict=True)
                ]
            )
        merged.append(combined)
    return merged[0], merged[1], common


def transfer(term, reindex):
    mid, rad, scale = term
    return [mid[k] for k in reindex], [rad[k] for k in reindex], scale


def seed_coefficients(seed):
    key = str(seed)
    compact_du, columns = quad.integer_frame(seed, atlas)
    block = published.split(f"def seed{seed} : Witness where\n", 1)[1].split(
        "\n  radius :=", 1
    )[0]
    source_den = source.read_numbers(block.split("  frame := ⟨", 1)[1])[0]
    native_du = 36 * 2**80 * source_den
    assert native_du % compact_du == 0
    u = quad.delta_columns(rescale(columns, native_du // compact_du))
    z_flat = source.read_numbers(
        quadratic_text.split(
            f"def z{seed} : Matrix (Fin 21) (Fin 16) ℤ := Matrix.of ![", 1
        )[1].split("\n/--", 1)[0]
    )
    assert len(z_flat) == 21 * 16 and q_dyad == 2**40
    native_q = quad.delta_columns(
        quad.apply_normal(basis, [z_flat[j::16] for j in range(16)])
    )
    native_dq = x_den * q_dyad
    normal = quad.delta_columns(basis)
    m, e = quad.integer_weight(seed)
    inv = row_data[key]["left_inverse_numerators"]

    def tensor(components, den):
        mid, rad = quad.tensor_derivative(m, e, inv, components)
        return mid, rad, common_projection * den

    mixed = tensor([u, native_q], native_du * native_dq)
    cubic = tensor([u, u, u], native_du**3)
    trip = list(product(range(4), repeat=3))
    trip_index = {indices: i for i, indices in enumerate(trip)}
    cubic_combined = combine(
        [
            mixed,
            transfer(mixed, [trip_index[j, i, k] for i, j, k in trip]),
            transfer(mixed, [trip_index[k, i, j] for i, j, k in trip]),
            cubic,
        ]
    )
    q2 = tensor([native_q, native_q], native_dq**2)
    u2q = tensor([u, u, native_q], native_du**2 * native_dq)
    pure = tensor([u, u, u, u], native_du**4)
    cubes = list(product(range(4), repeat=4))
    cube_index = {indices: i for i, indices in enumerate(cubes)}
    quadratic_pairings = [
        q2,
        transfer(q2, [cube_index[a, c, b, d] for a, b, c, d in cubes]),
        transfer(q2, [cube_index[a, d, b, c] for a, b, c, d in cubes]),
    ]
    mixed_pairings = []
    for i, j in combinations(range(4), 2):
        k, l = tuple(k for k in range(4) if k not in (i, j))
        mixed_pairings.append(
            transfer(u2q, [cube_index[v[k], v[l], v[i], v[j]] for v in cubes])
        )
    quartic_combined = combine([*quadratic_pairings, *mixed_pairings, pure])
    j1 = tensor([u, normal], native_du * x_den)
    n2 = tensor([normal, normal], x_den**2)
    j2 = combine(
        [
            tensor([native_q, normal], native_dq * x_den),
            tensor([u, u, normal], native_du**2 * x_den),
        ]
    )
    return dict(
        zip(labels, [cubic_combined, quartic_combined, j1, n2, j2], strict=True)
    )


def equivalent(actual, expected):
    actual_mid, actual_width, actual_den = actual
    expected_mid, expected_width, expected_den = expected
    return all(
        actual_entry * expected_den == expected_entry * actual_den
        for actual_component, expected_component in (
            (actual_mid, expected_mid),
            (actual_width, expected_width),
        )
        for actual_col, expected_col in zip(
            actual_component, expected_component, strict=True
        )
        for actual_entry, expected_entry in zip(actual_col, expected_col, strict=True)
    )


def replay(seed):
    actual = seed_coefficients(seed)
    checked = {}
    original = quad.interval_operator

    def capture(mid, rad, den, known):
        name = labels[len(checked)]
        assert equivalent(actual[name], (mid, rad, den)), (seed, name)
        contents = json.dumps([mid, rad, den], separators=(",", ":")).encode()
        checked[name] = sha256(contents).hexdigest()
        return original(mid, rad, den, known)

    try:
        quad.interval_operator = capture
        scale, rest = quad.scaled_columns(
            source.read_normal_columns(frame_path, basis_path)
        )
        expected = quad.calc_one(
            seed,
            row_data[str(seed)],
            atlas,
            quad.delta_columns(rest),
            scale,
            old[str(seed)],
        )
        assert expected == old[str(seed)] and set(checked) == set(labels)
    finally:
        quad.interval_operator = original
    print(f"Seed {seed}: all five signed tensor boxes agree entrywise.", flush=True)
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", type=Path, help="Write a new receipt at the given path."
    )
    args = parser.parse_args()
    inputs = (
        ATLAS,
        quad.RECEIPT,
        source.RECEIPT,
        frame_path,
        basis_path,
        box / "QuadraticFrameData.lean",
        source.MUB6 / "FourierSeedEnclosures/Group00.lean",
        *(box / f"Seed{seed}.lean" for seed in source.SEEDS),
    )
    checked = {
        "input_sha256": {
            str(path.relative_to(root)): source.sha(path) for path in inputs
        },
        "scope": "Exact integer comparison of the native phase-grid midpoint and width with each original rational box. The physical Lean projections are checked separately.",
        "seeds": {str(seed): replay(seed) for seed in source.SEEDS},
    }
    if args.write:
        with args.write.open("x") as stream:
            stream.write(json.dumps(checked, indent=2) + "\n")
    else:
        assert json.loads(receipt.read_bytes()) == checked, receipt


if __name__ == "__main__":
    main()
