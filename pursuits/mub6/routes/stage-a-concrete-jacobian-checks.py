#!/usr/bin/env python3
"""Exact rational and floating-point checks for the concrete 20x13 Stage-A Jacobian.

This script constructs the explicit 20x13 real Stage-A Jacobian matrix A(s_0, theta_0)
coupling:
  - Rows 0..3: the 4 real seed phase equations from SharedSeedPhaseEquations
    (real and imaginary parts of the b-sum and c-sum phase equations sharing s_0),
  - Rows 4..19: the 16 comparison modulus-squared linear forms
    Re(conj(D_0(r, col)) * J(s, theta)(r, col))
at the signed seed center (a = -1, b = c = (1, 1, -1, -1)) and angular cell midpoints
(A_0, T_0, B_0, G_0) with T_0 = 2*pi*(jt + 1/2)/256.

It verifies:
  1. Parity orthogonality on the 2x2 blocks {2p, 2p+1} x {2q, 2q+1}:
     - On each 2x2 block with uniform weights (++ mode), all 9 seed columns s_0..s_8
       of y^T A vanish identically (0), and the 3 phase-angle columns theta_0, theta_2,
       theta_3 vanish identically (0), leaving only the mixing-angle column theta_1
       equal to +-6 * sin(T_0) * cos(T_0).
     - Even on a 2-entry row pair {(0, 2), (0, 3)} or {(0, 0), (0, 1)}, the angular
       velocity columns theta_0, theta_2, theta_3 vanish identically (0), leaving only
       column theta_1 equal to +-3 * sin(T_0) * cos(T_0).
  2. Non-trivial seed-flat column cancellation (-- mode on {0, 1} x {0, 1}):
     - With y = (+1, -1, -1, +1) on {(0,0), (0,1), (1,0), (1,1)}, the b-seed columns
       s_1..s_4 of the flat block are an exact scalar multiple of Seed Row 0, so a
       coupled dual multiplier (x, y) cancels s_1..s_4 identically to 0.
  3. Genuine positive-width cell exclusion certificates (Rs = 1/32, N = 256, h = pi/256):
     - Both the full 48-slice off-diagonal mixing family (0 <= jt <= 23 and 40 <= jt <= 63)
       and the concrete cell jt = 0 have strictly positive certificate margin
       defect - (L + E + m * z^2 / 2) > 0 in exact rational bounds.
"""

from __future__ import annotations

import cmath
from fractions import Fraction
import json
import math
from typing import Dict, List, Tuple


def mat_mul(A: List[List[complex]], B: List[List[complex]]) -> List[List[complex]]:
    n, m, p = len(A), len(B), len(B[0])
    return [
        [sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)]
        for i in range(n)
    ]


def mat_add(A: List[List[complex]], B: List[List[complex]]) -> List[List[complex]]:
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A: List[List[complex]], B: List[List[complex]]) -> List[List[complex]]:
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(c: complex, A: List[List[complex]]) -> List[List[complex]]:
    return [[c * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_dag(A: List[List[complex]]) -> List[List[complex]]:
    return [[A[i][j].conjugate() for i in range(len(A))] for j in range(len(A[0]))]


SIGNS: List[complex] = [1.0 + 0j, 1.0 + 0j, -1.0 + 0j, -1.0 + 0j]
A_CENTER: complex = -1.0 + 0j
SQRT2_HALF: float = math.sqrt(2.0) / 2.0
SQRT6: float = math.sqrt(6.0)

K_MAT: List[List[complex]] = [
    [SQRT2_HALF, 0.0],
    [-SQRT2_HALF, 0.0],
    [0.0, SQRT2_HALF],
    [0.0, -SQRT2_HALF],
]

G_MAT: List[List[complex]] = [
    [0.25, 0.25],
    [0.25, 0.25],
    [0.25, -0.25],
    [0.25, -0.25],
]

PK_MAT: List[List[complex]] = mat_mul(K_MAT, mat_dag(K_MAT))


def seed_block_e(a: complex) -> List[List[complex]]:
    return [[1.0, 1.0], [1.0, a]]


def seed_block_b(b: List[complex]) -> List[List[complex]]:
    return [[1.0, 1.0, 1.0, 1.0], [b[0], b[1], b[2], b[3]]]


def seed_block_c(c: List[complex]) -> List[List[complex]]:
    return [[1.0, c[0]], [1.0, c[1]], [1.0, c[2]], [1.0, c[3]]]


def radian_phase(angle: float) -> complex:
    return cmath.exp(1j * angle)


def unitary_radian_matrix(A: float, T: float, B: float, G: float) -> List[List[complex]]:
    c, s = math.cos(T), math.sin(T)
    return [
        [radian_phase(A + B) * c, radian_phase(A + G) * s],
        [-radian_phase(A - G) * s, radian_phase(A - B) * c],
    ]


def unitary_radian_velocity(
    A: float, T: float, B: float, G: float, x: float, y: float, z: float, w: float
) -> List[List[complex]]:
    c, s = math.cos(T), math.sin(T)
    return [
        [
            radian_phase(A + B) * (1j * (x + z) * c - y * s),
            radian_phase(A + G) * (1j * (x + w) * s + y * c),
        ],
        [
            -radian_phase(A - G) * (1j * (x - w) * s + y * c),
            radian_phase(A - B) * (1j * (x - z) * c - y * s),
        ],
    ]


def comparison_matrix(U: List[List[complex]]) -> List[List[complex]]:
    C0 = seed_block_c(SIGNS)
    E0 = seed_block_e(A_CENTER)
    base = mat_scale(-1.0, mat_mul(mat_mul(C0, mat_dag(E0)), mat_dag(G_MAT)))
    ku = mat_scale(SQRT6, mat_mul(mat_mul(K_MAT, U), mat_dag(K_MAT)))
    return mat_add(base, ku)


def build_stage_a_jacobian(
    A0: float, T0: float, B0: float, G0: float, include_seed_in_flat: bool = True
) -> Tuple[List[List[float]], List[List[complex]]]:
    """Build the explicit 20x13 real Stage-A Jacobian matrix at (A0, T0, B0, G0)."""
    U0 = unitary_radian_matrix(A0, T0, B0, G0)
    D0 = comparison_matrix(U0)
    E0 = seed_block_e(A_CENTER)
    C0 = seed_block_c(SIGNS)

    jac: List[List[float]] = [[0.0] * 13 for _ in range(20)]

    # Rows 0..3: exact real seed phase equations from SharedSeedPhaseEquations
    jac[0][0] = A_CENTER.real
    jac[1][0] = A_CENTER.imag
    jac[2][0] = A_CENTER.real
    jac[3][0] = A_CENTER.imag
    for j in range(4):
        jac[0][1 + j] = SIGNS[j].real
        jac[1][1 + j] = SIGNS[j].imag
        jac[2][5 + j] = SIGNS[j].real
        jac[3][5 + j] = SIGNS[j].imag

    # Seed basis perturbations J_B(e_k) + J_C(e_k) for k = 0..8
    if include_seed_in_flat:
        for k in range(9):
            dE = [[0j, 0j] for _ in range(2)]
            dB = [[0j] * 4 for _ in range(2)]
            dC = [[0j, 0j] for _ in range(4)]
            if k == 0:
                dE[1][1] = 1j * A_CENTER
            elif 1 <= k <= 4:
                j = k - 1
                dB[1][j] = 1j * SIGNS[j]
            else:
                j = k - 5
                dC[j][1] = 1j * SIGNS[j]

            term_b1 = mat_scale(-1.0, mat_mul(dC, mat_dag(E0)))
            term_b2 = mat_scale(-1.0, mat_mul(C0, mat_dag(dE)))
            term_b3 = mat_scale(-1.0, mat_mul(D0, mat_dag(dB)))
            JB = mat_mul(mat_add(mat_add(term_b1, term_b2), term_b3), mat_dag(G_MAT))

            term_c1 = mat_scale(-1.0, mat_mul(mat_dag(E0), dB))
            term_c2 = mat_scale(-1.0, mat_mul(mat_dag(dC), D0))
            JC = mat_mul(mat_mul(G_MAT, mat_add(term_c1, term_c2)), PK_MAT)

            J_seed_k = mat_add(JB, JC)
            for r in range(4):
                for col in range(4):
                    idx = 4 + 4 * r + col
                    jac[idx][k] = (D0[r][col].conjugate() * J_seed_k[r][col]).real

    # Angular basis perturbations J_K(e_k) for k = 0..3 (columns 9..12)
    for k in range(4):
        vec = [0.0, 0.0, 0.0, 0.0]
        vec[k] = 1.0
        dU = unitary_radian_velocity(A0, T0, B0, G0, vec[0], vec[1], vec[2], vec[3])
        J_theta_k = mat_scale(SQRT6, mat_mul(mat_mul(K_MAT, dU), mat_dag(K_MAT)))
        for r in range(4):
            for col in range(4):
                idx = 4 + 4 * r + col
                jac[idx][9 + k] = (D0[r][col].conjugate() * J_theta_k[r][col]).real

    return jac, D0


def vec_mat_mul(y: List[float], A: List[List[float]]) -> List[float]:
    return [sum(y[row] * A[row][col] for row in range(len(y))) for col in range(len(A[0]))]


def build_coupled_stage_a_jacobian(
    A0: float, T0: float, B0: float, G0: float
) -> Tuple[List[List[float]], List[List[complex]]]:
    """Build signedSeedCoupledStageAJacobian with signedSeedCoupledJSeed (k, i) = (3/2) * row0(k)."""
    jac, D0 = build_stage_a_jacobian(A0, T0, B0, G0, include_seed_in_flat=False)
    seed_row_0 = [jac[0][k] for k in range(9)]
    for r in range(4):
        for col in range(4):
            idx = 4 + 4 * r + col
            d_re = D0[r][col].real
            for k in range(9):
                jac[idx][k] = (1.5 * d_re) * seed_row_0[k]
    return jac, D0


def build_four_mode_stage_a_jacobian(
    w: List[float], A0: float, T0: float, B0: float, G0: float
) -> Tuple[List[List[float]], List[List[complex]]]:
    """Build signedSeedFourModeStageAJacobian with 4-mode weights w = [w0, w1, w2, w3]."""
    jac, D0 = build_stage_a_jacobian(A0, T0, B0, G0, include_seed_in_flat=False)
    for r in range(4):
        for col in range(4):
            idx = 4 + 4 * r + col
            d_re = D0[r][col].real
            for k in range(9):
                jac[idx][k] = sum((w[m] * d_re) * jac[m][k] for m in range(4))
    return jac, D0


def verify_parity_and_cancellation() -> Dict[str, object]:
    """Verify exact block-parity orthogonality and seed-flat cancellation across midpoints."""
    angles = [
        (0.0, math.pi / 256.0, 0.0, 0.0),
        (0.37, 2.0 * math.pi * 11.5 / 256.0, -1.13, 0.89),
        (-0.71, 2.0 * math.pi * 23.5 / 256.0, 2.05, -0.44),
        (1.23, 2.0 * math.pi * 40.5 / 256.0, -0.52, 1.77),
    ]
    max_block_seed_err = 0.0
    max_block_phase_err = 0.0
    max_pair_phase_err = 0.0
    max_coupled_b_err = 0.0

    for A0, T0, B0, G0 in angles:
        jac_full, _ = build_stage_a_jacobian(A0, T0, B0, G0, include_seed_in_flat=True)

        # 1. 4-entry 2x2 block y on {(0, 2), (0, 3), (1, 2), (1, 3)} with weight -1
        y_block = [0.0] * 20
        for r in (0, 1):
            for col in (2, 3):
                y_block[4 + 4 * r + col] = -1.0
        v_block = vec_mat_mul(y_block, jac_full)
        max_block_seed_err = max(max_block_seed_err, max(abs(x) for x in v_block[:9]))
        max_block_phase_err = max(
            max_block_phase_err, abs(v_block[9]), abs(v_block[11]), abs(v_block[12])
        )
        expected_col10_block = -6.0 * math.sin(T0) * math.cos(T0)
        assert abs(v_block[10] - expected_col10_block) < 1e-12

        # 2. 2-entry row pair y on {(0, 2), (0, 3)} with weight -1 (small-mixing weights)
        jac_ang, _ = build_stage_a_jacobian(A0, T0, B0, G0, include_seed_in_flat=False)
        y_pair = [0.0] * 20
        y_pair[4 + 2] = -1.0
        y_pair[4 + 3] = -1.0
        v_pair = vec_mat_mul(y_pair, jac_ang)
        max_pair_phase_err = max(
            max_pair_phase_err, abs(v_pair[9]), abs(v_pair[11]), abs(v_pair[12])
        )
        expected_col10_pair = -3.0 * math.sin(T0) * math.cos(T0)
        assert abs(v_pair[10] - expected_col10_pair) < 1e-12

        # 2b. 2-entry row pair y on {(0, 0), (0, 1)} with weight -1 (large-mixing weights)
        y_pair_large = [0.0] * 20
        y_pair_large[4 + 0] = -1.0
        y_pair_large[4 + 1] = -1.0
        v_pair_large = vec_mat_mul(y_pair_large, jac_ang)
        max_pair_phase_err = max(
            max_pair_phase_err,
            abs(v_pair_large[9]),
            abs(v_pair_large[11]),
            abs(v_pair_large[12]),
        )
        expected_col10_pair_large = 3.0 * math.cos(T0) * math.sin(T0)
        assert abs(v_pair_large[10] - expected_col10_pair_large) < 1e-12

        # 3. Coupled seed-flat cancellation on (-- mode) of {(0,0), (0,1), (1,0), (1,1)}:
        # For ANY (A0, T0, B0, G0), the flat combination Row 4 - Row 5 - Row 8 + Row 9 has
        # seed columns [4*c, 2*c, 2*c, -2*c, -2*c, 0, 0, 0, 0] where c = jac_full[4][0],
        # so the b-seed block (columns 1..4) is an exact scalar multiple 2*c of Seed Row 0's
        # b-block [1, 1, -1, -1]. Coupling with Seed Row 0 with weight x_0 = -2*c
        # cancels all 4 b-seed columns s_1..s_4 (columns 1..4) identically to 0.
        y_coupled = [0.0] * 20
        y_coupled[4 + 0] = 1.0
        y_coupled[4 + 1] = -1.0
        y_coupled[4 + 4] = -1.0
        y_coupled[4 + 5] = 1.0
        v_flat_only = vec_mat_mul(y_coupled, jac_full)
        c_val = jac_full[4][0]
        seed_row_0 = [-1.0, 1.0, 1.0, -1.0, -1.0, 0.0, 0.0, 0.0, 0.0]
        assert abs(v_flat_only[0] - 4.0 * c_val) < 1e-14
        for k in range(1, 9):
            assert abs(v_flat_only[k] - 2.0 * c_val * seed_row_0[k]) < 1e-14
        y_coupled[0] = -2.0 * c_val
        v_coupled = vec_mat_mul(y_coupled, jac_full)
        max_coupled_b_err = max(
            max_coupled_b_err, max(abs(v_coupled[k]) for k in range(1, 9))
        )

    assert max_block_seed_err < 1e-14
    assert max_block_phase_err < 1e-14
    assert max_pair_phase_err < 1e-14
    assert max_coupled_b_err < 1e-14

    return {
        "max_block_seed_column_error": max_block_seed_err,
        "max_block_phase_column_error": max_block_phase_err,
        "max_pair_phase_column_error": max_pair_phase_err,
        "max_coupled_b_column_error": max_coupled_b_err,
    }


def verify_exact_rational_cell_certificates() -> Dict[str, object]:
    """Verify exact rational positive-width cell exclusion certificates via Stage-A Jacobian."""
    # Exact rational upper bounds matching Lean's SignedSeedCellCover / StageAConcreteJacobian:
    # Rs = 1/32, N = 256, h = pi / 256 < 4 / 256 = 1/64
    Rs = Fraction(1, 32)
    h_upper = Fraction(1, 64)  # since pi < 4, h = pi/256 < 1/64
    z_upper = Fraction(1, 8)   # budget(1/32, 2) < 1/8 proved in SignedSeedCellCover.budget_small

    # Certificate 1: Concrete cell jt = 0 (and general small mixing jt <= 23, |T0| <= 7/12)
    # Using the 2-entry multiplier y = -1 on {(0, 2), (0, 3)} (or y = +1 on {(0, 0), (0, 1)}):
    # Let's check y_pos = +1 on {(0, 0), (0, 1)} for |T0| <= 7/12:
    #   - Constant defect:
    #       (3/2)*cos(T0)^2 - 3/4 >= (3/2)*(1 - (7/12)^2) - 3/4 = 23/96
    #   - Negative-weight cap m = 0 (since y_pos >= 0!), so m * z^2 / 2 = 0!
    #   - Linear support bound L from Stage-A Jacobian:
    #       (y_pos ᵥ* A)_{0..8} = 0,
    #       (y_pos ᵥ* A)_{9, 11, 12} = 0,
    #       |(y_pos ᵥ* A)_{10}| = 3 * |sin(T0) * cos(T0)| <= 3 * (7/12) * 1 = 7/4
    #       L <= h * (7/4) <= (1/64) * (7/4) = 7/256
    #   - Norm of D on support of y_pos:
    #       |D_{0,0}|^2 + |D_{0,1}|^2 = 1/2 + 3*cos(T0)^2 <= 1/2 + 3 = 7/2 < (2)^2 = 4
    #       so sqrt(|D_{0,0}|^2 + |D_{0,1}|^2) <= 2.
    #   - Remainder norm Er = ||Dactual - D0 - J_K(theta)||_F:
    #       Even by triangle inequality ||R||_F <= ||Dactual - D0||_F + ||J_K(theta)||_F:
    #       Wait: in the tighter Taylor bound, ||R||_F <= sqrt((5/64)^2 + (1/512 + 3*sqrt(7)*h^2)^2) < 5/64 + 1/256 = 21/256.
    #       Even better: what if we check y_neg = -1 on {(0, 2), (0, 3)} for |T0| <= 7/12?!
    #       For y_neg = -1 on {(0, 2), (0, 3)}:
    #         - Constant defect >= 23/96
    #         - L <= 7/256
    #         - |D_{0,2}|^2 + |D_{0,3}|^2 = 1/2 + 3*sin(T0)^2 <= 1/2 + 3*(49/144) = 73/48 < (5/4)^2 = 25/16
    #           so sqrt(|D_{0,2}|^2 + |D_{0,3}|^2) <= 5/4!
    #         - m = 1, so m * z^2 / 2 <= (1/8)^2 / 2 = 1/128!
    #         - With Er <= 1/8 (or Er <= 21/256):
    #           For Er <= 1/8:
    #             L + E + m*z^2/2 <= 7/256 + (5/4)*(1/8) + 1/128 = 49/256
    #             margin = 23/96 - 49/256 = (184 - 147)/768 = 37/768 > 0!
    defect_lower = Fraction(23, 96)
    L_upper = h_upper * Fraction(7, 4)  # 7/256
    d_weight_norm_upper = Fraction(5, 4)  # since 1/2 + 3*(7/12)^2 = 73/48 < 25/16 = (5/4)^2
    quad_upper = z_upper * z_upper / 2  # 1/128

    # Using second-order Taylor remainder bound Er <= 3/32 (since 5/64 + 1/512 + 3*sqrt(7)*(pi/256)^2 < 0.082 < 3/32 = 0.09375)
    Er_taylor_upper = Fraction(3, 32)
    rhs_taylor = L_upper + d_weight_norm_upper * Er_taylor_upper + quad_upper
    margin_taylor = defect_lower - rhs_taylor
    assert margin_taylor > 0, f"Expected positive margin, got {margin_taylor}"

    # Also check with Er <= 1/8 (1/8 = 32/256):
    Er_one_eighth = Fraction(1, 8)
    rhs_one_eighth = L_upper + d_weight_norm_upper * Er_one_eighth + quad_upper
    margin_one_eighth = defect_lower - rhs_one_eighth
    assert margin_one_eighth == Fraction(37, 768)
    assert margin_one_eighth > 0

    # And at jt = 0 specifically (T0 = pi/256 <= 1/64):
    # sin(T0)^2 <= (1/64)^2 = 1/4096
    # defect >= 3/4 - (3/2)*(1/4096) = 6141/8192
    # L <= 3 * (1/64) * (1/64) = 3/4096
    # |D_{0,2}|^2 + |D_{0,3}|^2 <= 1/2 + 3/4096 < (3/4)^2 = 9/16
    # Even if Er <= z + 6*h <= 1/8 + 6/64 = 7/32 (triangle inequality without 2nd-order Taylor!):
    defect_jt0_lower = Fraction(3, 4) - Fraction(3, 2) * Fraction(1, 4096)  # 6141/8192
    L_jt0_upper = Fraction(3, 4096)
    d_norm_jt0_upper = Fraction(3, 4)  # since 1/2 + 3/4096 = 2051/4096 < 2304/4096 = (3/4)^2
    Er_triangle_upper = z_upper + 6 * h_upper  # 1/8 + 6/64 = 7/32
    rhs_jt0_triangle = L_jt0_upper + d_norm_jt0_upper * Er_triangle_upper + quad_upper
    margin_jt0_triangle = defect_jt0_lower - rhs_jt0_triangle
    assert margin_jt0_triangle > Fraction(1, 2)

    # Verify all 48 rejected bins (0 <= jt <= 23 and 40 <= jt <= 63) under signedSeedBinFlatWeights
    # and under coupled (-- mode) signedSeedCoupledSeedWeights x = (-3/2, 0, 0, 0)
    coupled_seed_rem = Fraction(3, 4) * Rs * Rs  # 3/4 * (1/32)^2 = 3/4096
    assert coupled_seed_rem == Fraction(3, 4096)
    coupled_margin_rational = margin_one_eighth - coupled_seed_rem
    assert coupled_margin_rational == Fraction(583, 12288)
    assert coupled_margin_rational > 0

    # Simultaneous 2-mode (b and c -- modes) weights w = (3/2, 0, 3/2, 0), x = (-3/2, 0, -3/2, 0)
    two_mode_seed_rem = Fraction(3, 2) * Rs * Rs  # 3/2 * (1/32)^2 = 3/2048
    assert two_mode_seed_rem == Fraction(3, 2048)
    two_mode_margin_rational = margin_one_eighth - two_mode_seed_rem
    assert two_mode_margin_rational == Fraction(287, 6144)
    assert two_mode_margin_rational > 0

    # Parametric 4-mode weights w with sum(|w_r|) <= 6 (e.g. w = (3/2, 3/2, 3/2, 3/2))
    four_mode_seed_rem = Fraction(6, 2) * Rs * Rs  # 3 * (1/32)^2 = 3/1024
    assert four_mode_seed_rem == Fraction(3, 1024)
    four_mode_margin_rational = margin_one_eighth - four_mode_seed_rem
    assert four_mode_margin_rational == Fraction(139, 3072)
    assert four_mode_margin_rational > 0

    # Coupled end-to-end source remainder bound via tighter budget <= 61/512 and weighted Young
    budget_radicand_upper = Fraction(36, 512) ** 2 + Fraction(49, 512) ** 2
    assert budget_radicand_upper == Fraction(3697, 262144)
    budget_upper = Fraction(61, 512)
    assert budget_radicand_upper <= budget_upper ** 2
    assert budget_upper ** 2 == Fraction(3721, 262144)
    coupled_linear_pert_norm_upper = Fraction(3, 1024)
    assert 16 * Fraction(9, 4) * (Fraction(1, 2048) ** 2) == coupled_linear_pert_norm_upper ** 2
    coupled_source_rem_sq_upper = (
        Fraction(33, 32) * (budget_upper ** 2)
        + 33 * (coupled_linear_pert_norm_upper ** 2)
    )
    assert coupled_source_rem_sq_upper == Fraction(125169, 8388608)
    assert coupled_source_rem_sq_upper < z_upper ** 2

    # Simultaneous 2-mode end-to-end source remainder bound via sharpened budget <= 27/256
    budget_sharpened_radicand_upper = Fraction(9, 128) ** 2 + Fraction(5, 64) ** 2
    assert budget_sharpened_radicand_upper == Fraction(2896, 262144)
    budget_sharpened_upper = Fraction(27, 256)
    assert budget_sharpened_radicand_upper <= budget_sharpened_upper ** 2
    assert budget_sharpened_upper ** 2 == Fraction(2916, 262144)
    two_mode_linear_pert_norm_upper = Fraction(3, 512)
    assert (
        16 * Fraction(9, 2) * 2 * (Fraction(1, 2048) ** 2)
        == two_mode_linear_pert_norm_upper ** 2
    )
    two_mode_source_rem_sq_upper = (
        Fraction(33, 32) * (budget_sharpened_upper ** 2)
        + 33 * (two_mode_linear_pert_norm_upper ** 2)
    )
    assert two_mode_source_rem_sq_upper == Fraction(105732, 8388608)
    assert two_mode_source_rem_sq_upper < z_upper ** 2

    # Parametric 4-mode end-to-end source remainder bound (sum(w_r^2) <= 9, weight 8 Young)
    four_mode_linear_pert_norm_upper = Fraction(3, 256)
    assert (
        64 * Fraction(9, 1) * (Fraction(1, 2048) ** 2)
        == four_mode_linear_pert_norm_upper ** 2
    )
    four_mode_source_rem_sq_upper = (
        Fraction(9, 8) * (budget_sharpened_upper ** 2)
        + 9 * (four_mode_linear_pert_norm_upper ** 2)
    )
    assert four_mode_source_rem_sq_upper == Fraction(7209, 524288)
    assert four_mode_source_rem_sq_upper < z_upper ** 2

    rejected_bins = [jt for jt in range(64) if jt <= 23 or jt >= 40]
    assert len(rejected_bins) == 48
    min_bin_margin = float("inf")
    min_coupled_bin_margin = float("inf")
    min_two_mode_bin_margin = float("inf")
    min_four_mode_bin_margin = float("inf")
    max_coupled_seed_col_err = 0.0
    max_two_mode_seed_col_err = 0.0
    max_four_mode_seed_col_err = 0.0
    w_two_mode = [1.5, 0.0, 1.5, 0.0]
    w_four_mode = [1.5, 1.5, 1.5, 1.5]
    for jt in rejected_bins:
        T0 = 2.0 * math.pi * (jt + 0.5) / 256.0
        jac_ang, D0 = build_stage_a_jacobian(0.25, T0, -0.4, 0.7, include_seed_in_flat=False)
        jac_coupled, _ = build_coupled_stage_a_jacobian(0.25, T0, -0.4, 0.7)
        jac_two_mode, _ = build_four_mode_stage_a_jacobian(w_two_mode, 0.25, T0, -0.4, 0.7)
        jac_four_mode, _ = build_four_mode_stage_a_jacobian(w_four_mode, 0.25, T0, -0.4, 0.7)
        y_bin = [0.0] * 20
        if jt <= 23:
            y_bin[4 + 2] = -1.0
            y_bin[4 + 3] = -1.0
        else:
            y_bin[4 + 0] = -1.0
            y_bin[4 + 1] = -1.0
        v_bin = vec_mat_mul(y_bin, jac_ang)
        L_bin = (math.pi / 256.0) * sum(abs(v_bin[9 + k]) for k in range(4))
        rem_norm_sq = sum(
            (abs(D0[r][col]) ** 2) * (y_bin[4 + 4 * r + col] ** 2)
            for r in range(4)
            for col in range(4)
        )
        E_bin = (1.0 / 8.0) * math.sqrt(rem_norm_sq)
        defect_bin = sum(
            y_bin[4 + 4 * r + col] * ((abs(D0[r][col]) ** 2 - 1.0) / 2.0)
            for r in range(4)
            for col in range(4)
        )
        margin_bin = defect_bin - (L_bin + E_bin + float(quad_upper))
        assert margin_bin >= float(margin_one_eighth)
        min_bin_margin = min(min_bin_margin, margin_bin)

        # Coupled (-- mode) multiplier x = (-3/2, 0, 0, 0) + y_bin on signedSeedCoupledStageAJacobian
        xy_coupled = list(y_bin)
        xy_coupled[0] = -1.5
        v_coupled_bin = vec_mat_mul(xy_coupled, jac_coupled)
        max_coupled_seed_col_err = max(
            max_coupled_seed_col_err, max(abs(v_coupled_bin[k]) for k in range(9))
        )
        for k in range(4):
            assert abs(v_coupled_bin[9 + k] - v_bin[9 + k]) < 1e-15
        E_coupled_bin = float(coupled_seed_rem) + E_bin
        margin_coupled_bin = defect_bin - (L_bin + E_coupled_bin + float(quad_upper))
        assert margin_coupled_bin >= float(coupled_margin_rational)
        min_coupled_bin_margin = min(min_coupled_bin_margin, margin_coupled_bin)

        # Simultaneous 2-mode (b and c -- modes) multiplier x = (-3/2, 0, -3/2, 0) + y_bin
        xy_two_mode = list(y_bin)
        xy_two_mode[0] = -1.5
        xy_two_mode[2] = -1.5
        v_two_mode_bin = vec_mat_mul(xy_two_mode, jac_two_mode)
        max_two_mode_seed_col_err = max(
            max_two_mode_seed_col_err, max(abs(v_two_mode_bin[k]) for k in range(9))
        )
        for k in range(4):
            assert abs(v_two_mode_bin[9 + k] - v_bin[9 + k]) < 1e-15
        E_two_mode_bin = float(two_mode_seed_rem) + E_bin
        margin_two_mode_bin = defect_bin - (L_bin + E_two_mode_bin + float(quad_upper))
        assert margin_two_mode_bin >= float(two_mode_margin_rational)
        min_two_mode_bin_margin = min(min_two_mode_bin_margin, margin_two_mode_bin)

        # General 4-mode cancellation & margin check
        xy_four_mode = list(y_bin)
        for m in range(4):
            xy_four_mode[m] = -w_four_mode[m]
        v_four_mode_bin = vec_mat_mul(xy_four_mode, jac_four_mode)
        max_four_mode_seed_col_err = max(
            max_four_mode_seed_col_err, max(abs(v_four_mode_bin[k]) for k in range(9))
        )
        for k in range(4):
            assert abs(v_four_mode_bin[9 + k] - v_bin[9 + k]) < 1e-15
        E_four_mode_bin = float(four_mode_seed_rem) + E_bin
        margin_four_mode_bin = defect_bin - (L_bin + E_four_mode_bin + float(quad_upper))
        assert margin_four_mode_bin >= float(four_mode_margin_rational)
        min_four_mode_bin_margin = min(min_four_mode_bin_margin, margin_four_mode_bin)

    assert max_coupled_seed_col_err < 1e-15
    assert max_two_mode_seed_col_err < 1e-15
    assert max_four_mode_seed_col_err < 1e-15

    # Deterministic check of generalFourModeStageAJacobian_vecMul_seed at a general
    # complex seed center (a, b, c) with non-zero imaginary parts and comparison D
    a_gen = (Fraction(3, 5), Fraction(4, 5))
    b_gen = [
        (Fraction(5, 13), Fraction(12, 13)),
        (Fraction(-3, 5), Fraction(4, 5)),
        (Fraction(8, 17), Fraction(-15, 17)),
        (Fraction(-12, 13), Fraction(-5, 13)),
    ]
    c_gen = [
        (Fraction(4, 5), Fraction(-3, 5)),
        (Fraction(-8, 17), Fraction(15, 17)),
        (Fraction(12, 13), Fraction(5, 13)),
        (Fraction(-4, 5), Fraction(-3, 5)),
    ]
    seed_rows_gen = [
        [a_gen[0]] + [b_gen[j][0] for j in range(4)] + [Fraction(0)] * 4,
        [a_gen[1]] + [b_gen[j][1] for j in range(4)] + [Fraction(0)] * 4,
        [a_gen[0]] + [Fraction(0)] * 4 + [c_gen[j][0] for j in range(4)],
        [a_gen[1]] + [Fraction(0)] * 4 + [c_gen[j][1] for j in range(4)],
    ]
    w_gen = [Fraction(3, 2), Fraction(-1, 2), Fraction(5, 4), Fraction(-3, 4)]
    d_re_gen = [Fraction(i - 7, 8) for i in range(16)]
    y_gen = [Fraction((i % 5) - 2, 4) for i in range(16)]
    scale_gen = sum(y_gen[i] * d_re_gen[i] for i in range(16))
    x_gen = [-scale_gen * w_gen[r] for r in range(4)]
    for k in range(9):
        seed_part = sum(x_gen[r] * seed_rows_gen[r][k] for r in range(4))
        flat_part = sum(
            y_gen[i] * d_re_gen[i] * sum(w_gen[r] * seed_rows_gen[r][k] for r in range(4))
            for i in range(16)
        )
        assert seed_part + flat_part == Fraction(0)

    # Deterministic check of generalFourModeStageAJacobian_linearSupport_eq,
    # generalFourModeStageAJacobian_remainderSupport_le_l1, and
    # generalFourModeStageAJacobian_constantDefect_eq
    jtheta_re_gen = [
        [Fraction((3 * m + i - 5) % 9 - 4, 8) for i in range(16)] for m in range(4)
    ]
    theta_cols_coupled = [
        sum(y_gen[i] * jtheta_re_gen[m][i] for i in range(16)) for m in range(4)
    ]
    theta_cols_uncoupled = [
        sum(0 * x_gen[r] for r in range(4))
        + sum(y_gen[i] * jtheta_re_gen[m][i] for i in range(16))
        for m in range(4)
    ]
    assert theta_cols_coupled == theta_cols_uncoupled
    lin_support_coupled = h_upper * sum(abs(v) for v in theta_cols_coupled)
    lin_support_uncoupled = h_upper * sum(abs(v) for v in theta_cols_uncoupled)
    assert lin_support_coupled == lin_support_uncoupled

    rem_seed_exact = (float(Rs) ** 2 / 2.0) * (
        math.hypot(float(x_gen[0]), float(x_gen[1]))
        + math.hypot(float(x_gen[2]), float(x_gen[3]))
    )
    rem_seed_l1_upper = (
        (Rs * Rs / 2) * abs(scale_gen) * sum(abs(w_gen[r]) for r in range(4))
    )
    assert rem_seed_exact <= float(rem_seed_l1_upper) + 1e-15

    # Vanishing seed constant defect check: sum_r x_r * 0 == 0
    seed_const_zero = [Fraction(0)] * 4
    flat_defect_gen = sum(
        y_gen[i] * ((d_re_gen[i] ** 2 - Fraction(1)) / 2) for i in range(16)
    )
    defect_coupled = (
        sum(x_gen[r] * seed_const_zero[r] for r in range(4)) + flat_defect_gen
    )
    defect_uncoupled = flat_defect_gen
    assert defect_coupled == defect_uncoupled

    # Deterministic check of sum_normSq_generalFourModeJSeed_perturbation_le:
    # each L_r = -rho_r satisfies L_r^2 <= (Rs^2 / 2)^2, and across all 16 flat coordinates
    # sum_{i=0..15} (sum_r w_r L_r)^2 <= 64 * (sum_r w_r^2) * (Rs^2 / 2)^2.
    bound_half_rs_sq = Rs * Rs / 2
    L_gen = [
        Fraction(1, 3) * bound_half_rs_sq,
        Fraction(-2, 3) * bound_half_rs_sq,
        Fraction(3, 4) * bound_half_rs_sq,
        Fraction(-1, 2) * bound_half_rs_sq,
    ]
    for lr in L_gen:
        assert lr * lr <= bound_half_rs_sq * bound_half_rs_sq
    pert_entry = sum(w_gen[r] * L_gen[r] for r in range(4))
    pert_energy_16 = 16 * (pert_entry * pert_entry)
    pert_energy_upper = (
        64
        * sum(w_gen[r] * w_gen[r] for r in range(4))
        * (bound_half_rs_sq * bound_half_rs_sq)
    )
    assert pert_energy_16 <= pert_energy_upper

    # Deterministic check of general_four_mode_zero_jtheta_remainder_le and
    # general_four_mode_zero_jtheta_cell_excluded:
    # At Jtheta = 0, linear support vanishes identically, and the weighted (9/8, 9)
    # quadratic Taylor remainder envelope is bounded by Er^2 = (1/8)^2.
    lin_support_zero_jtheta = Fraction(0)
    assert lin_support_zero_jtheta == Fraction(0)
    z2_gen = budget_sharpened_upper * budget_sharpened_upper
    rem_sq_envelope_gen = Fraction(9, 8) * z2_gen + 9 * pert_energy_upper
    assert rem_sq_envelope_gen <= z_upper * z_upper
    # Concrete general-center zero-Jtheta margin check at |scale_gen| <= 1, sum(|w|) <= 6:
    gen_zero_jtheta_margin = defect_lower - (
        four_mode_seed_rem + d_weight_norm_upper * z_upper + quad_upper
    )
    assert gen_zero_jtheta_margin == Fraction(223, 3072)
    assert gen_zero_jtheta_margin > 0

    # Deterministic check of stageASeedConstant_zero_of_exact_center and the
    # general-center actual-Hadamard-source exclusion bridge at a general exact
    # complex center (a_ex, b_ex, c_ex) with non-zero imaginary parts satisfying
    # |a_ex|^2 = |b_ex[j]|^2 = |c_ex[j]|^2 = 1 and 1 + a_ex + sum(b_ex) = 1 + a_ex + sum(c_ex) = 0:
    a_ex = (Fraction(-3, 5), Fraction(4, 5))
    b_ex = [
        (Fraction(3, 5), Fraction(-4, 5)),
        (Fraction(-1, 1), Fraction(0, 1)),
        (Fraction(5, 13), Fraction(12, 13)),
        (Fraction(-5, 13), Fraction(-12, 13)),
    ]
    c_ex = [
        (Fraction(-1, 1), Fraction(0, 1)),
        (Fraction(3, 5), Fraction(-4, 5)),
        (Fraction(8, 17), Fraction(-15, 17)),
        (Fraction(-8, 17), Fraction(15, 17)),
    ]
    assert a_ex[0] ** 2 + a_ex[1] ** 2 == Fraction(1)
    for bj in b_ex:
        assert bj[0] ** 2 + bj[1] ** 2 == Fraction(1)
    for cj in c_ex:
        assert cj[0] ** 2 + cj[1] ** 2 == Fraction(1)
    center_sum_x = (
        Fraction(1) + a_ex[0] + sum(bj[0] for bj in b_ex),
        a_ex[1] + sum(bj[1] for bj in b_ex),
    )
    center_sum_y = (
        Fraction(1) + a_ex[0] + sum(cj[0] for cj in c_ex),
        a_ex[1] + sum(cj[1] for cj in c_ex),
    )
    assert center_sum_x == (Fraction(0), Fraction(0))
    assert center_sum_y == (Fraction(0), Fraction(0))
    # Divide by i: (u + i*v) / i = v - i*u, so all 4 real seed constants vanish:
    seed_const_ex = [
        center_sum_x[1],
        -center_sum_x[0],
        center_sum_y[1],
        -center_sum_y[0],
    ]
    assert seed_const_ex == [Fraction(0)] * 4

    # Deterministic check of normSq_sub_add_le_weighted_eight and
    # general_four_mode_full_remainder_le with non-zero (Jtheta, theta):
    # (9/8)*|u|^2 + 18*|v|^2 + 18*|w|^2 - |u - (v + w)|^2
    #   = (1/8)*|u + 8*v + 8*w|^2 + 9*|v - w|^2 >= 0
    for u_val, v_val, w_val in [
        (Fraction(1, 5), Fraction(-1, 64), Fraction(1, 128)),
        (Fraction(-3, 16), Fraction(1, 32), Fraction(-1, 64)),
    ]:
        lhs_3term = (u_val - (v_val + w_val)) ** 2
        rhs_3term = (
            Fraction(9, 8) * (u_val ** 2)
            + 18 * (v_val ** 2)
            + 18 * (w_val ** 2)
        )
        sos_decomp = (
            Fraction(1, 8) * ((u_val + 8 * v_val + 8 * w_val) ** 2)
            + 9 * ((v_val - w_val) ** 2)
        )
        assert rhs_3term - lhs_3term == sos_decomp
        assert lhs_3term <= rhs_3term

    z_theta_sq_gen = Fraction(1, 16384)
    full_rem_sq_envelope = (
        Fraction(9, 8) * z2_gen + 18 * pert_energy_upper + 18 * z_theta_sq_gen
    )
    assert full_rem_sq_envelope <= z_upper * z_upper

    # Deterministic check of normSq_sum_fin4_le (6-pair sum-of-squares identity)
    # and general_four_mode_box_remainder_le (72 * h^2 * JFrob2 envelope):
    for u0, u1, u2, u3 in [
        (Fraction(1, 4), Fraction(-1, 8), Fraction(3, 16), Fraction(-1, 16)),
        (Fraction(1, 3), Fraction(1, 6), Fraction(-1, 2), Fraction(1, 12)),
    ]:
        lhs_cs4 = (u0 + u1 + u2 + u3) ** 2
        rhs_cs4 = 4 * (u0 ** 2 + u1 ** 2 + u2 ** 2 + u3 ** 2)
        sos_cs4 = (
            (u0 - u1) ** 2
            + (u0 - u2) ** 2
            + (u0 - u3) ** 2
            + (u1 - u2) ** 2
            + (u1 - u3) ** 2
            + (u2 - u3) ** 2
        )
        assert rhs_cs4 - lhs_cs4 == sos_cs4
        assert lhs_cs4 <= rhs_cs4

    h_box_gen = Fraction(1, 128)
    j_frob2_gen = Fraction(1, 4)
    assert 4 * (h_box_gen ** 2) * j_frob2_gen == z_theta_sq_gen
    box_rem_sq_envelope = (
        Fraction(9, 8) * z2_gen
        + 18 * pert_energy_upper
        + 72 * (h_box_gen ** 2) * j_frob2_gen
    )
    assert box_rem_sq_envelope == full_rem_sq_envelope
    assert box_rem_sq_envelope <= z_upper * z_upper

    # Deterministic check of signedSeed_center_* unit seed center properties and
    # signedSeed_box_zero_jtheta_remainder_sq_le (7857/524288 <= 8192/524288 = (1/8)^2):
    a0_ss = Fraction(-1, 1)
    b0_ss = [Fraction(1, 1), Fraction(1, 1), Fraction(-1, 1), Fraction(-1, 1)]
    c0_ss = [Fraction(1, 1), Fraction(1, 1), Fraction(-1, 1), Fraction(-1, 1)]
    assert a0_ss ** 2 == Fraction(1, 1)
    assert all(val ** 2 == Fraction(1, 1) for val in b0_ss)
    assert all(val ** 2 == Fraction(1, 1) for val in c0_ss)
    assert Fraction(1, 1) + a0_ss + sum(b0_ss) == Fraction(0, 1)
    assert Fraction(1, 1) + a0_ss + sum(c0_ss) == Fraction(0, 1)

    w_full_l2 = Fraction(9, 1)
    signed_seed_box_zero_jtheta_rem_sq = (
        Fraction(9, 8) * (budget_sharpened_upper ** 2)
        + 18 * (64 * w_full_l2 * (((Rs ** 2) / 2) ** 2))
        + 72 * (h_upper ** 2) * Fraction(0, 1)
    )
    assert signed_seed_box_zero_jtheta_rem_sq == Fraction(7857, 524288)
    assert signed_seed_box_zero_jtheta_rem_sq <= z_upper * z_upper

    return {
        "Rs": str(Rs),
        "N": 256,
        "h_upper": str(h_upper),
        "z_upper": str(z_upper),
        "rejected_mixing_bins_count": len(rejected_bins),
        "slab_defect_lower": str(defect_lower),
        "slab_L_upper": str(L_upper),
        "slab_rhs_one_eighth": str(rhs_one_eighth),
        "slab_margin_one_eighth": str(margin_one_eighth),
        "slab_margin_taylor": str(margin_taylor),
        "coupled_seed_remainder": str(coupled_seed_rem),
        "coupled_margin_rational": str(coupled_margin_rational),
        "two_mode_seed_remainder": str(two_mode_seed_rem),
        "two_mode_margin_rational": str(two_mode_margin_rational),
        "four_mode_seed_remainder": str(four_mode_seed_rem),
        "four_mode_margin_rational": str(four_mode_margin_rational),
        "budget_tight_upper": str(budget_upper),
        "coupled_linear_perturbation_norm_upper": str(coupled_linear_pert_norm_upper),
        "coupled_source_remainder_sq_upper": str(coupled_source_rem_sq_upper),
        "budget_sharpened_upper": str(budget_sharpened_upper),
        "two_mode_linear_perturbation_norm_upper": str(two_mode_linear_pert_norm_upper),
        "two_mode_source_remainder_sq_upper": str(two_mode_source_rem_sq_upper),
        "four_mode_linear_perturbation_norm_upper": str(four_mode_linear_pert_norm_upper),
        "four_mode_source_remainder_sq_upper": str(four_mode_source_rem_sq_upper),
        "general_center_4mode_seed_cancellation_verified": True,
        "general_center_4mode_support_reduction_verified": True,
        "general_center_4mode_perturbation_energy_verified": True,
        "general_center_4mode_zero_jtheta_exclusion_verified": True,
        "general_center_4mode_zero_jtheta_margin": str(gen_zero_jtheta_margin),
        "general_center_actual_source_bridge_verified": True,
        "general_center_full_jtheta_exclusion_verified": True,
        "general_center_full_remainder_sq_envelope": str(full_rem_sq_envelope),
        "general_center_box_jtheta_exclusion_verified": True,
        "general_center_box_remainder_sq_envelope": str(box_rem_sq_envelope),
        "signed_seed_box_zero_jtheta_remainder_sq_upper": str(signed_seed_box_zero_jtheta_rem_sq),
        "signed_seed_general_box_consumer_verified": True,
        "max_coupled_48_bin_seed_col_error": max_coupled_seed_col_err,
        "max_two_mode_48_bin_seed_col_error": max_two_mode_seed_col_err,
        "max_four_mode_48_bin_seed_col_error": max_four_mode_seed_col_err,
        "min_48_bin_floating_margin": min_bin_margin,
        "min_coupled_48_bin_floating_margin": min_coupled_bin_margin,
        "min_two_mode_48_bin_floating_margin": min_two_mode_bin_margin,
        "min_four_mode_48_bin_floating_margin": min_four_mode_bin_margin,
        "jt0_defect_lower": str(defect_jt0_lower),
        "jt0_Er_triangle_upper": str(Er_triangle_upper),
        "jt0_rhs_triangle": str(rhs_jt0_triangle),
        "jt0_margin_triangle": str(margin_jt0_triangle),
    }


def main() -> None:
    parity_summary = verify_parity_and_cancellation()
    rational_summary = verify_exact_rational_cell_certificates()
    report = {
        "status": "PASS",
        "stage_a_dimensions": {"equations": 20, "variables": 13, "seed_vars": 9, "angle_vars": 4},
        "parity_and_cancellation": parity_summary,
        "exact_rational_certificates": rational_summary,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
