#!/usr/bin/env python3
"""Exact finite checks supporting an UNFORMALIZED MUB6 research derivation.

No Lean invocation, no network, no Git operations, no project modifications.
These checks do not certify continuous coverage or a four-basis exclusion.
Runs with the Python standard library, including under python -O.
"""
from __future__ import annotations

import itertools
import json
from fractions import Fraction as Q

BASE_SHA = "fd591e4ae714e9a8b6fb67872c770420afa496b8"
Pair = tuple[int, int]  # a + b*sqrt(-3)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def mul(x: Pair, y: Pair) -> Pair:
    return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])


def conj(x: Pair) -> Pair:
    return (x[0], -x[1])


def center_twice(signs: tuple[int, ...]) -> list[list[Pair]]:
    require(len(signs) == 4 and all(s in (-1, 1) for s in signs), "invalid signs")
    H = [[(2, 0) for _ in range(6)] for _ in range(6)]
    H[1][1] = (-2, 0)
    for k, s in enumerate((1, 1, -1, -1)):
        H[1][k+2] = (2*s, 0)
        H[k+2][1] = (2*s, 0)
    for i, j in itertools.product(range(4), repeat=2):
        offset = 1 if i >= 2 and j >= 2 else -1
        imag = signs[2*(i//2) + j//2] * (-1 if i % 2 else 1) * (-1 if j % 2 else 1)
        H[i+2][j+2] = (offset, imag)
    return H


def run_checks() -> dict:
    R, span, polar = Q(1, 32), Q(39, 640), Q(1, 1024)
    E = Q(1089, 65536)
    comparisons = [
        ("sqrt2_upper", Q(2), Q(17,12)**2),
        ("Astar_upper", Q(17,12)+R, Q(29,20)),
        ("sqrt6_upper", Q(6), Q(49,20)**2),
        ("deficit_upper", Q(7,2048), Q(1,256)),
        ("deficit_below_two", Q(1,256), Q(2)),
        ("direct_polar_distance_squared", span**2+polar**2, Q(1,16)**2),
        ("small_energy_regime", E, Q(1,8)),
        ("scalar_t_squared", Q(1,72), Q(1,64)),
        ("imaginary_part_squared_lower", Q(1,4), Q(17,48)),
        ("rounding_x_coefficient", Q(17,16), Q(6,5)),
        ("rounding_t_coefficient", Q(3,2), Q(9,5)),
        ("rounding_distance_below_one_squared", E/5, Q(1)),
        ("kernel_rounding_budget_squared", 6*E/5, Q(73,512)**2),
        ("complete_matrix_distance_squared", R**2+span**2+Q(147,1024)**2, Q(1,6)**2),
        ("phase_radius_vs_admitted_radius", Q(1,36), Q(3,100)),
    ]
    rational_results = []
    for name, left, right in comparisons:
        require(left < right, f"failed inequality: {name}")
        rational_results.append({"name": name, "left": str(left), "right": str(right),
                                 "positive_margin": str(right-left)})
    require(span == R*(Q(49,20)+Q(29,20))/2, "span constant mismatch")
    require(E == ((2+Q(1,16))*Q(1,16))**2, "energy constant mismatch")
    require(polar + Q(73,512) == Q(147,1024), "kernel budget mismatch")
    require(R**2+span**2+Q(147,1024)**2 == Q(663169,26214400), "sum mismatch")

    base = center_twice((1,1,1,-1))
    row_labels, col_labels = [0,3,4,2,1,5], [0,3,2,4,5,1]
    twice_zeta_powers: list[Pair] = [(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)]
    require(sorted(row_labels) == list(range(6)), "row labels not bijective")
    require(sorted(col_labels) == list(range(6)), "column labels not bijective")
    for i, j in itertools.product(range(6), repeat=2):
        require(base[i][j] == twice_zeta_powers[row_labels[i]*col_labels[j] % 6],
                "prototype-Fourier identity failed")

    orbit_results = []
    for s in itertools.product((-1,1), repeat=4):
        if s[0]*s[1]*s[2]*s[3] != -1:
            continue
        H = center_twice(s)
        for row in H:
            for z in row:
                require(mul(conj(z), z) == (4,0), "not flat")
        for i, j in itertools.product(range(6), repeat=2):
            terms = [mul(conj(H[k][i]), H[k][j]) for k in range(6)]
            total = (sum(t[0] for t in terms), sum(t[1] for t in terms))
            require(total == (24 if i == j else 0, 0), "Gram identity failed")
        rows, cols = list(range(6)), list(range(6))
        for k, sign in enumerate((s[0], s[2])):
            if sign < 0:
                rows[2+2*k], rows[3+2*k] = rows[3+2*k], rows[2+2*k]
        if s[0]*s[1] < 0:
            cols[4], cols[5] = cols[5], cols[4]
        for i, j in itertools.product(range(6), repeat=2):
            require(H[i][j] == base[rows[i]][cols[j]], "orbit identity failed")
            require(H[i][j] == twice_zeta_powers[
                row_labels[rows[i]]*col_labels[cols[j]] % 6], "Fourier transport failed")
        orbit_results.append({"signs": s, "row_permutation": rows, "column_permutation": cols,
            "fourier_row_labels": [row_labels[i] for i in rows],
            "fourier_column_labels": [col_labels[j] for j in cols]})
    require(len(orbit_results) == 8, "incomplete good-sign enumeration")
    return {
        "base_sha": BASE_SHA,
        "scope": "Exact rational margins and eight finite matrix identities only",
        "continuous_coverage_formalized": False,
        "lean_run": False,
        "four_basis_exclusion": False,
        "user_host_execution": False,
        "rational_strict_comparisons": rational_results,
        "rational_equalities_checked": 4,
        "prototype_fourier_rows": row_labels,
        "prototype_fourier_columns": col_labels,
        "eight_center_results": orbit_results,
        "status": "FINITE_CHECKS_PASS_NOT_A_GLOBAL_PROOF",
    }


if __name__ == "__main__":
    print(json.dumps(run_checks(), ensure_ascii=False, indent=2))
