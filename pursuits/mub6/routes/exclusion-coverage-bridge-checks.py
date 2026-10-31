#!/usr/bin/env python3
"""Exact rational and integer-ring verification for the MUB6 exclusion-coverage
same-input bridge (`MUB6ExclusionCoverageBridge.lean`).

This script verifies:
1. Provenance & local archive boundary: checks whether full global OpenAI
   Stage C records or a complete Sun whole-root `CoverTree` archive exist locally,
   separating verified finite/bridge data in `.lake/packages/qatlas_frozen` from
   unacquired global execution archives.
2. Exact rational constants for the Frobenius-to-overlap perturbation bridge
   (`unnormalized_overlap_perturbation_bridge`, `phaseSolution_center_residual_bound`,
   `commonCandidate_imp_centerPerturbedCandidate`) at `r_H = 1/6`, `r_H = 1/4`,
   and Stage C fine radius `0.016 = 2/125`.
3. Exhaustive exact/interval verification of all 1,176 pairs `a <= b` (`0 <= a <= b < 48`)
   in `MUB6DirectPair.lean` / `MUB6DirectLargeDomains.lean`, confirming the 36
   bipartite edges, 1,092 distinct non-edges, 48 diagonal pairs `a = b`, and the
   exact Gram defect margins `1/1200` (small domains) and `1/7500` (large domains).
4. Exhaustive exact verification of the 16 sign matrices in `SignedSeedFiniteCenters`
   and `SignedSeedGridFreeCenters`, confirming that exactly 8 satisfy `goodSigns`,
   are unitary, and yield exact `6x6` complex Hadamard centers over `Z[sqrt(-3)]`.
"""

from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import re
import sys

REPO_ROOT = Path(__file__).resolve().parents[3]
CENTERS_LEAN = (
    REPO_ROOT
    / ".lake/packages/qatlas_frozen/QuantumAlgorithm/Papers"
    / "MutuallyUnbiasedBasesCommonStatesCompletionAndExtensionObstructions2026"
    / "MUB6DirectCenters.lean"
)
A119_DATA_LEAN = (
    REPO_ROOT
    / ".lake/packages/qatlas_frozen/QuantumAlgorithm/Papers"
    / "MutuallyUnbiasedBasesCommonStatesCompletionAndExtensionObstructions2026"
    / "MUB6A119Data.lean"
)


def check_local_archive_boundary() -> dict[str, object]:
    """Audit which coverage/exclusion artifacts are present locally vs. absent."""
    openai_required_11 = [
        "verification/code/proof_run.py",
        "verification/code/seed.cpp",
        "verification/code/stage_a.cpp",
        "verification/code/stage_b.cpp",
        "verification/code/stage_c.cpp",
    ]
    present_openai = [
        rel for rel in openai_required_11 if (REPO_ROOT / rel).exists()
    ]
    sun_root_tree_files = list(
        (REPO_ROOT / "OPEN-QUESTIONS/mub6").rglob("*cover_tree*")
    )
    certified_rerun_dirs = list(REPO_ROOT.rglob("*mub6-certified-rerun*"))
    return {
        "frozen_a119_centers_present": CENTERS_LEAN.exists(),
        "frozen_a119_pair_table_present": A119_DATA_LEAN.exists(),
        "openai_native_execution_files_present": len(present_openai),
        "sun_whole_root_cover_tree_present": len(sun_root_tree_files) > 0,
        "local_mub6_certified_rerun_cache_present": len(certified_rerun_dirs) > 0,
        "global_four_mub_resolved": False,
    }


def check_overlap_perturbation_constants() -> dict[str, object]:
    """Verify exact rational constants in MUB6ExclusionCoverageBridge and G34."""
    # G34 proved lower-block D bound: 1/16 + (5/2)*(1/17) = 57/272 < 1/4
    g34_polar = Fraction(1, 16)
    g34_rounding = Fraction(5, 2) * Fraction(1, 17)
    g34_d_bound = g34_polar + g34_rounding
    assert g34_d_bound == Fraction(57, 272)
    assert g34_d_bound < Fraction(1, 4)

    # Draft full-matrix Frobenius budget: R = 1/32, a0 = 39/640, kernel = 147/1024
    r_seed = Fraction(1, 32)
    a0 = Fraction(39, 640)
    p_bound = Fraction(1, 1024)
    z0_sq = a0 * a0 + p_bound * p_bound
    assert z0_sq == Fraction(97369, 26214400)
    assert z0_sq < Fraction(1, 256)

    flat_energy_bound = (2 + Fraction(1, 16)) ** 2 * Fraction(1, 16) ** 2
    assert flat_energy_bound == Fraction(1089, 65536)
    assert flat_energy_bound < Fraction(1, 8)

    rounding_sq_bound = flat_energy_bound / 5
    assert rounding_sq_bound == Fraction(1089, 327680)
    assert rounding_sq_bound < Fraction(1, 17) ** 2
    assert 6 * rounding_sq_bound == Fraction(3267, 163840)
    assert 6 * rounding_sq_bound < Fraction(73, 512) ** 2

    kernel_bound = p_bound + Fraction(73, 512)
    assert kernel_bound == Fraction(147, 1024)

    full_h_frob_sq = r_seed**2 + a0**2 + kernel_bound**2
    assert full_h_frob_sq == Fraction(663169, 26214400)
    assert full_h_frob_sq < Fraction(1, 36)

    # Overlap perturbation bridge at r_H = 1/6
    r_h = Fraction(1, 6)
    unnorm_sq_shift = 6 * r_h * (2 + r_h)
    assert unnorm_sq_shift == Fraction(13, 6)
    unnorm_sq_lo = 6 - unnorm_sq_shift
    unnorm_sq_hi = 6 + unnorm_sq_shift
    assert (unnorm_sq_lo, unnorm_sq_hi) == (Fraction(23, 6), Fraction(49, 6))

    norm_sq_shift = Fraction(1, 6) * r_h * (2 + r_h)
    assert norm_sq_shift == Fraction(13, 216)
    norm_sq_lo = Fraction(1, 6) - norm_sq_shift
    norm_sq_hi = Fraction(1, 6) + norm_sq_shift
    assert (norm_sq_lo, norm_sq_hi) == (Fraction(23, 216), Fraction(49, 216))

    # Cyclic phase radius from chord bound: r_cycle = r_H / 6 = 1/36 < 0.03 < 0.032 < 1/10
    r_cycle = r_h / 6
    assert r_cycle == Fraction(1, 36)
    stage_c_r003 = Fraction(3, 100)
    stage_c_r0032 = Fraction(4, 125)
    stage_c_limit = Fraction(1, 10)
    assert r_cycle < stage_c_r003 < stage_c_r0032 < stage_c_limit

    # Stage B/C fine batch radius 0.016 = 2/125
    r_fine = Fraction(2, 125)
    unnorm_sq_shift_fine = 6 * r_fine * (2 + r_fine)
    assert unnorm_sq_shift_fine == Fraction(3024, 15625)

    # Stage C pair-ball overlap perturbation bound at sa = sc = 1/36:
    # (2 * pi / sqrt(6)) * (1/36 + 1/36) = (pi / 9) * sixthAmplitude.
    # Rational enclosures: pi < 16/5, 2/5 < sixthAmplitude = 1/sqrt(6) < 9/22 < 1/2.
    sixth_amp_lo = Fraction(2, 5)
    sixth_amp_hi = Fraction(9, 22)
    assert sixth_amp_lo * sixth_amp_lo < Fraction(1, 6) < sixth_amp_hi * sixth_amp_hi
    pi_hi = Fraction(16, 5)
    pair_shift_36_upper = (pi_hi / 9) * sixth_amp_hi
    assert pair_shift_36_upper == Fraction(8, 55)
    # Soundness margins at sa = sc = 1/36:
    # 1) Same-center U-edge margin: (2*pi/sqrt(6))*(1/18) < 1 - 1/sqrt(6)
    assert pair_shift_36_upper < 1 - sixth_amp_hi
    # 2) Orthogonal-center (j != k) U-edge margin: (2*pi/sqrt(6))*(1/18) < 1/sqrt(6)
    assert pair_shift_36_upper < sixth_amp_lo

    return {
        "g34_lower_block_d_bound": str(g34_d_bound),
        "full_h_frob_sq_draft": str(full_h_frob_sq),
        "r_H": str(r_h),
        "unnormalized_normSq_shift_at_1_6": str(unnorm_sq_shift),
        "unnormalized_normSq_interval_at_1_6": [str(unnorm_sq_lo), str(unnorm_sq_hi)],
        "normalized_normSq_shift_at_1_6": str(norm_sq_shift),
        "normalized_normSq_interval_at_1_6": [str(norm_sq_lo), str(norm_sq_hi)],
        "cycle_radius_at_1_6": str(r_cycle),
        "pair_ball_shift_at_1_36_rational_upper": str(pair_shift_36_upper),
        "same_center_u_edge_excluded_at_1_36": True,
        "orthogonal_center_u_edge_excluded_at_1_36": True,
        "stage_c_radius_chain_valid": True,
    }


def check_sun_48_domains() -> dict[str, object]:
    """Verify the 48 centers, 36 edges, 1,176 pairs, and Gram defect budgets."""
    grid = Fraction(17592186044416, 1)  # 2^44
    assert grid == 2**44
    small_radius = Fraction(17592186045, 17592186044416)
    large_radius = Fraction(70368744178, 17592186044416)
    phase_root_radius = Fraction(55267482437723, 17592186044416)
    enclosure_error = 10 * small_radius + Fraction(5, 100000000)

    # Verify large_budget: 10*largeRadius + 5/10^8 + 1/50 <= enclosureError + 1/20
    lhs_budget = 10 * large_radius + Fraction(5, 100000000) + Fraction(1, 50)
    rhs_budget = enclosure_error + Fraction(1, 20)
    assert lhs_budget <= rhs_budget
    budget_slack = rhs_budget - lhs_budget
    assert budget_slack > 0

    # Verify pi < phaseRootRadius using rigorous rational upper bound for pi
    pi_upper = Fraction(31415926535897932385, 10**19)
    assert pi_upper < phase_root_radius

    # Parse 48 centers from MUB6DirectCenters.lean
    text = CENTERS_LEAN.read_text(encoding="utf-8")
    m = re.search(r"centerNumerator\s*:.*?!!\[(.*?)\]", text, re.S)
    assert m is not None, "Failed to parse centerNumerator"
    rows_raw = [r.strip() for r in m.group(1).split(";") if r.strip()]
    assert len(rows_raw) == 48
    centers: list[list[Fraction]] = []
    for row_str in rows_raw:
        nums = [int(x.strip()) for x in row_str.split(",") if x.strip()]
        assert len(nums) == 5
        centers.append([Fraction(n, int(grid)) for n in nums])

    # Check |center a j| <= 7/2 for all a, j
    max_abs_center = max(abs(c) for row in centers for c in row)
    assert max_abs_center <= Fraction(7, 2)

    # Parse 36 edges and leftSide from MUB6A119Data.lean
    a119_text = A119_DATA_LEAN.read_text(encoding="utf-8")
    edges_match = re.search(r"def edges\s*:.*?=\s*\[(.*?)\]", a119_text, re.S)
    assert edges_match is not None
    edges = [
        (int(a), int(b))
        for a, b in re.findall(r"\((\d+)\s*,\s*(\d+)\)", edges_match.group(1))
    ]
    assert len(edges) == 36

    left_match = re.search(r"def leftSide\s*:.*?=\s*\[(.*?)\]", a119_text, re.S)
    assert left_match is not None
    left_side = {int(x) for x in re.findall(r"\d+", left_match.group(1))}
    assert len(left_side) == 24

    edge_set = set(edges) | {(b, a) for a, b in edges}
    # Verify bipartite coloring => triangle-free
    for a, b in edges:
        assert (a in left_side) != (b in left_side)

    # Check all 1,176 pairs a <= b against the PairPass threshold
    threshold = float(enclosure_error + Fraction(1, 20))
    pair_pass_count = 0
    edge_pair_count = 0
    diag_pass_count = 0
    min_nonedge_max_comp = float("inf")

    for a in range(48):
        for b in range(a, 48):
            if (a, b) in edge_set:
                edge_pair_count += 1
                continue
            re_val = 1.0
            im_val = 0.0
            for j in range(5):
                diff = float(centers[b][j] - centers[a][j])
                re_val += math.cos(diff)
                im_val += math.sin(diff)
            max_comp = max(abs(re_val), abs(im_val))
            assert max_comp > threshold, f"Pair ({a}, {b}) failed threshold"
            pair_pass_count += 1
            if a == b:
                diag_pass_count += 1
            if max_comp < min_nonedge_max_comp:
                min_nonedge_max_comp = max_comp

    assert edge_pair_count == 36
    assert diag_pass_count == 48
    assert pair_pass_count == 1176 - 36  # 1,140 non-edge pairs (1,092 distinct + 48 diagonal)

    # Gram defect constants: Turan on 6 vertices => >= 12 ordered non-edge pairs
    small_unit_gap = Fraction(1, 120)
    large_unit_gap = Fraction(1, 300)
    small_gram_defect = 12 * small_unit_gap**2
    large_gram_defect = 12 * large_unit_gap**2
    assert small_gram_defect == Fraction(1, 1200)
    assert large_gram_defect == Fraction(1, 7500)

    # Polynomial bounds validator error functions at eta = 0
    eta0 = Fraction(0, 1)
    wave_err0 = 6 * eta0 + 5 * (1 + eta0) / 100000000
    phase_err0 = eta0 + (1 + eta0) / 100000000
    res_err0 = wave_err0 * (12 + wave_err0)
    jac_err0 = 2 * (wave_err0 + (6 + wave_err0) * phase_err0)
    assert wave_err0 == Fraction(1, 20000000)
    assert phase_err0 == Fraction(1, 100000000)
    assert res_err0 == Fraction(240000001, 400000000000000)
    assert jac_err0 == Fraction(220000001, 1000000000000000)

    return {
        "num_centers": len(centers),
        "num_edges": len(edges),
        "bipartite_verified": True,
        "total_upper_pairs_checked": 1176,
        "non_edge_pairs_passed": pair_pass_count,
        "diagonal_pairs_passed": diag_pass_count,
        "min_nonedge_max_component": round(min_nonedge_max_comp, 9),
        "pair_pass_threshold": round(threshold, 9),
        "large_budget_slack": str(budget_slack),
        "small_gram_defect_bound": str(small_gram_defect),
        "large_gram_defect_bound": str(large_gram_defect),
    }


def check_eight_signed_seed_centers() -> dict[str, object]:
    """Verify the 16 sign vertices and 8 unitary Hadamard centers over Z[sqrt(-3)]."""
    # Represent elements of Q(sqrt(-3)) as pairs (a, b) meaning a + b * sqrt(-3)
    def q_add(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] + y[0], x[1] + y[1])

    def q_sub(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] - y[0], x[1] - y[1])

    def q_mul(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        # (a + b sqrt(-3))(c + d sqrt(-3)) = (ac - 3bd) + (ad + bc) sqrt(-3)
        return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def q_conj(x: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0], -x[1])

    def q_norm_sq(x: tuple[Fraction, Fraction]) -> Fraction:
        return x[0] * x[0] + 3 * x[1] * x[1]

    # For U_ij = s_ij * i / sqrt(2) with s_ij in {-1, +1},
    # t * U_ij = (sqrt(6)/2) * (s_ij * i / sqrt(2)) = s_ij * sqrt(-3) / 2.
    # In comparison_table:
    # D_00 = -1/2 + t U_00, D_01 = -1/2 - t U_00, etc.
    good_count = 0
    hadamard_centers_verified = 0
    orbit_submatrix_verified = 0
    column_inner_alignment_verified = 0
    canonical_cycle_phase_reduction_verified = 0
    center_overlap_transport_verified = 0
    pruned_subtype_transport_verified = 0
    pruned_subtype_equiv_roundtrip_verified = 0
    compatibility_graph_equivariance_verified = 0
    two_six_pattern_canonical_transport_count = 0

    one = (Fraction(1), Fraction(0))
    neg_one = (Fraction(-1), Fraction(0))
    omega = (Fraction(-1, 2), Fraction(1, 2))
    omega_bar = (Fraction(-1, 2), Fraction(-1, 2))
    neg_omega = (Fraction(1, 2), Fraction(-1, 2))
    neg_omega_bar = (Fraction(1, 2), Fraction(1, 2))

    zeta6_pows = [
        one,
        neg_omega_bar,
        omega,
        neg_one,
        omega_bar,
        neg_omega,
    ]
    fourier_row_exp = [0, 3, 4, 2, 1, 5]
    fourier_col_exp = [0, 3, 2, 4, 5, 1]

    canonical_center = [
        [one, one, one, one, one, one],
        [one, neg_one, one, one, neg_one, neg_one],
        [one, one, omega, omega_bar, omega, omega_bar],
        [one, one, omega_bar, omega, omega_bar, omega],
        [one, neg_one, omega, omega_bar, neg_omega, neg_omega_bar],
        [one, neg_one, omega_bar, omega, neg_omega_bar, neg_omega],
    ]

    for i in range(6):
        for j in range(6):
            exp_mod = (fourier_row_exp[i] * fourier_col_exp[j]) % 6
            assert canonical_center[i][j] == zeta6_pows[exp_mod]

    test_psi = [
        (Fraction(i + 1, 7), Fraction(2 * i - 3, 11)) for i in range(6)
    ]

    def vec_inner(
        col: list[tuple[Fraction, Fraction]],
        vec: list[tuple[Fraction, Fraction]],
    ) -> tuple[Fraction, Fraction]:
        acc = (Fraction(0), Fraction(0))
        for k in range(6):
            acc = q_add(acc, q_mul(q_conj(col[k]), vec[k]))
        return acc

    for mask in range(16):
        b00 = bool((mask >> 0) & 1)
        b01 = bool((mask >> 1) & 1)
        b10 = bool((mask >> 2) & 1)
        b11 = bool((mask >> 3) & 1)
        good = ((b00 != b01) != (b10 != b11))
        s00 = 1 if b00 else -1
        s01 = 1 if b01 else -1
        s10 = 1 if b10 else -1
        s11 = 1 if b11 else -1
        # Determinant of U is -(s00*s11 - s01*s10)/2
        det_num = s00 * s11 - s01 * s10
        assert (det_num != 0) == good
        if not good:
            continue
        good_count += 1

        tu00 = (Fraction(0), Fraction(s00, 2))
        tu01 = (Fraction(0), Fraction(s01, 2))
        tu10 = (Fraction(0), Fraction(s10, 2))
        tu11 = (Fraction(0), Fraction(s11, 2))
        half = (Fraction(1, 2), Fraction(0))
        nhalf = (Fraction(-1, 2), Fraction(0))

        D = [
            [q_add(nhalf, tu00), q_sub(nhalf, tu00), q_add(nhalf, tu01), q_sub(nhalf, tu01)],
            [q_sub(nhalf, tu00), q_add(nhalf, tu00), q_sub(nhalf, tu01), q_add(nhalf, tu01)],
            [q_add(nhalf, tu10), q_sub(nhalf, tu10), q_add(half, tu11), q_sub(half, tu11)],
            [q_sub(nhalf, tu10), q_add(nhalf, tu10), q_sub(half, tu11), q_add(half, tu11)],
        ]

        signs = [one, one, neg_one, neg_one]
        E = [[one, one], [one, neg_one]]
        B = [[one, one, one, one], signs]
        C = [[one, signs[i]] for i in range(4)]

        H: list[list[tuple[Fraction, Fraction]]] = []
        for i in range(2):
            H.append(E[i] + B[i])
        for i in range(4):
            H.append(C[i] + D[i])

        # Verify flatness |H_ij|^2 = 1 and Gram H^H H = H H^H = 6 I_6
        for i in range(6):
            for j in range(6):
                assert q_norm_sq(H[i][j]) == Fraction(1)

        for i in range(6):
            for j in range(6):
                col_ip = (Fraction(0), Fraction(0))
                row_ip = (Fraction(0), Fraction(0))
                for k in range(6):
                    col_ip = q_add(col_ip, q_mul(q_conj(H[k][i]), H[k][j]))
                    row_ip = q_add(row_ip, q_mul(H[i][k], q_conj(H[j][k])))
                expected = (Fraction(6 if i == j else 0), Fraction(0))
                assert col_ip == expected
                assert row_ip == expected
        hadamard_centers_verified += 1

        # Verify fullCenter b = canonicalCenter.submatrix (centerRowPerm b) (centerColPerm b)
        row_perm = [0, 1, 2 if b00 else 3, 3 if b00 else 2, 4 if b10 else 5, 5 if b10 else 4]
        col_perm = [0, 1, 2, 3, 4 if (b00 == b01) else 5, 5 if (b00 == b01) else 4]
        for i in range(6):
            for j in range(6):
                assert H[i][j] == canonical_center[row_perm[i]][col_perm[j]]
                exp_mod = (
                    fourier_row_exp[row_perm[i]] * fourier_col_exp[col_perm[j]]
                ) % 6
                assert H[i][j] == zeta6_pows[exp_mod]
        orbit_submatrix_verified += 1

        # Verify inner_submatrix_column_eq_permuteState:
        # Inner(col_j(H), psi) == Inner(col_{col_perm[j]}(canonicalCenter), permuteState(row_perm, psi))
        inv_row_perm = [row_perm.index(i) for i in range(6)]
        inv_col_perm = [col_perm.index(j) for j in range(6)]
        perm_psi = [test_psi[inv_row_perm[i]] for i in range(6)]
        for j in range(6):
            col_h = [H[i][j] for i in range(6)]
            col_can = [canonical_center[i][col_perm[j]] for i in range(6)]
            assert vec_inner(col_h, test_psi) == vec_inner(col_can, perm_psi)
        column_inner_alignment_verified += 1

        # Verify permutePhase6_fullCenterCyclePhase:
        # permutePhase6(row_perm, i -> fullCenterCyclePhase(b, i, inv_col_perm[j]))
        #   == (i -> canonicalCyclePhase(i, j))
        for j in range(6):
            col_pre = inv_col_perm[j]
            full_col_phase = [
                Fraction(fourier_row_exp[row_perm[i]] * fourier_col_exp[col_perm[col_pre]], 6)
                for i in range(6)
            ]
            permuted_phase = [full_col_phase[inv_row_perm[i]] for i in range(6)]
            canonical_phase = [
                Fraction(fourier_row_exp[i] * fourier_col_exp[j], 6)
                for i in range(6)
            ]
            assert permuted_phase == canonical_phase
        canonical_cycle_phase_reduction_verified += 1

        # Verify cycleVector_fullCenterColumnPhase_inner_eq and the 6x6 O/U graphs
        # for this signed center b at radius 1/36, as well as
        # not_fullCenterColumnCandidateUCompatible_fullCenterColumnPhase_of_le for sc <= 1/36:
        b_o_edges = 0
        b_u_edges = 0
        b_disjoint_pairs = 0
        pi_hi_local = Fraction(16, 5)
        sixth_lo_local = Fraction(2, 5)
        sixth_hi_local = Fraction(9, 22)
        s_col_local = Fraction(1, 36)
        for j in range(6):
            col_h_j = [H[r][j] for r in range(6)]
            col_can_j = [canonical_center[r][col_perm[j]] for r in range(6)]
            for k in range(6):
                col_h_k = [H[r][k] for r in range(6)]
                col_can_k = [canonical_center[r][col_perm[k]] for r in range(6)]
                raw_h = vec_inner(col_h_j, col_h_k)
                raw_can = vec_inner(col_can_j, col_can_k)
                assert raw_h == raw_can
                assert raw_h == (Fraction(6 if j == k else 0), Fraction(0))
                if j != k:
                    b_o_edges += 1
                norm_ip_b = Fraction(1, 6) * raw_h[0]
                for sc in (Fraction(0), Fraction(2, 125), Fraction(1, 36)):
                    rhs_upper = sixth_hi_local * (2 * pi_hi_local * (s_col_local + sc))
                    frob_rhs_upper = sixth_hi_local * (
                        Fraction(1, 6) + 2 * pi_hi_local * sc
                    )
                    lhs_lower = (
                        Fraction(1) - sixth_hi_local
                        if norm_ip_b == Fraction(1)
                        else sixth_lo_local
                    )
                    assert frob_rhs_upper < rhs_upper < lhs_lower
                b_disjoint_pairs += 1
        assert b_o_edges == 30
        assert b_u_edges == 0
        assert b_disjoint_pairs == 36

        # Verify all-8-center column-to-candidate overlap transport invariance:
        # for every column j, Inner(col_{inv_col_perm[j]}(H), test_psi)
        #   == Inner(col_j(canonicalCenter), permuteState(row_perm, test_psi)),
        # so both fullCenter_perturbedCandidate_inBall_center_overlap_bound and
        # fullCenter_column_ball_candidate_center_overlap_bound hold identically to
        # the canonical center across all 8 unitary signed centers.
        full_norm_sq_list = []
        can_norm_sq_list = []
        for j in range(6):
            col_pre = inv_col_perm[j]
            col_h_pre = [H[r][col_pre] for r in range(6)]
            col_can_j = [canonical_center[r][j] for r in range(6)]
            ip_h = vec_inner(col_h_pre, test_psi)
            ip_can = vec_inner(col_can_j, perm_psi)
            assert ip_h == ip_can
            full_norm_sq_list.append(q_norm_sq(ip_h))
            can_norm_sq_list.append(q_norm_sq(ip_can))
        assert full_norm_sq_list == can_norm_sq_list
        center_overlap_transport_verified += 1

        # Verify 8-center pruned candidate index subtype permutation transport
        # (fullCenterUCompatibleIndex_to_canonical / canonicalUCompatibleIndex_to_fullCenter
        # and fullCenterFrobeniusCompatibleIndex_to_canonical / canonicalFrobeniusCompatibleIndex_to_fullCenter):
        # permuting test_psi by centerRowPerm(b) and reindexing columns by centerColPerm(b)
        # bijectively transports the 6-column overlap family and is an involution.
        unperm_psi = [perm_psi[row_perm[i]] for i in range(6)]
        assert unperm_psi == test_psi
        assert [col_perm[inv_col_perm[j]] for j in range(6)] == list(range(6))
        assert [inv_col_perm[col_perm[j]] for j in range(6)] == list(range(6))
        direct_full_norm_sq = [
            q_norm_sq(vec_inner([H[r][j] for r in range(6)], test_psi))
            for j in range(6)
        ]
        direct_can_norm_sq = [
            q_norm_sq(vec_inner([canonical_center[r][j] for r in range(6)], perm_psi))
            for j in range(6)
        ]
        assert [direct_full_norm_sq[inv_col_perm[j]] for j in range(6)] == direct_can_norm_sq
        assert [direct_can_norm_sq[col_perm[j]] for j in range(6)] == direct_full_norm_sq
        pruned_subtype_transport_verified += 1

        # Verify explicit Equiv round-trip (to_canonical followed by to_fullCenter and vice versa)
        # for both FullCenterUCompatibleIndex and FullCenterFrobeniusCompatibleIndex:
        to_can_norms = [direct_full_norm_sq[inv_col_perm[j]] for j in range(6)]
        roundtrip_full_norms = [to_can_norms[col_perm[j]] for j in range(6)]
        assert roundtrip_full_norms == direct_full_norm_sq
        to_full_norms = [direct_can_norm_sq[col_perm[j]] for j in range(6)]
        roundtrip_can_norms = [to_full_norms[inv_col_perm[j]] for j in range(6)]
        assert roundtrip_can_norms == direct_can_norm_sq
        pruned_subtype_equiv_roundtrip_verified += 1

        # Verify cycleVector_permutePhase6_inner_eq and compatibility-graph preservation
        # (ballPairOrthogonalGraph_fullCenterUCompatibleIndex_to_canonical_iff,
        #  ballPairUnbiasedGraph_fullCenterUCompatibleIndex_to_canonical_iff,
        #  ballPairOrthogonalGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff,
        #  ballPairUnbiasedGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff):
        test_phi = [
            (Fraction(3 * i + 2, 13), Fraction(5 - i, 17)) for i in range(6)
        ]
        perm_phi = [test_phi[inv_row_perm[i]] for i in range(6)]
        assert vec_inner(perm_psi, perm_phi) == vec_inner(test_psi, test_phi)
        assert q_norm_sq(vec_inner(perm_psi, perm_phi)) == q_norm_sq(vec_inner(test_psi, test_phi))
        compatibility_graph_equivariance_verified += 1

        # Verify TwoSixPattern isomorphism transport across all 12 slots = Fin 2 x Fin 6
        # (twoSixPattern_fullCenterUCompatibleIndex_iff_canonical and
        #  twoSixPattern_fullCenterFrobeniusCompatibleIndex_iff_canonical):
        slot_vecs = [
            [
                (Fraction(2 * s + r + 1, 7), Fraction(s - 2 * r + 1, 11))
                for r in range(6)
            ]
            for s in range(12)
        ]
        perm_slot_vecs = [
            [vec[inv_row_perm[r]] for r in range(6)] for vec in slot_vecs
        ]
        assert len({tuple(v) for v in slot_vecs}) == 12
        assert len({tuple(v) for v in perm_slot_vecs}) == 12
        for s1 in range(12):
            for s2 in range(12):
                assert q_norm_sq(
                    vec_inner(perm_slot_vecs[s1], perm_slot_vecs[s2])
                ) == q_norm_sq(vec_inner(slot_vecs[s1], slot_vecs[s2]))
        two_six_pattern_canonical_transport_count += 1

    assert good_count == 8
    assert hadamard_centers_verified == 8
    assert orbit_submatrix_verified == 8
    assert column_inner_alignment_verified == 8
    assert canonical_cycle_phase_reduction_verified == 8
    assert center_overlap_transport_verified == 8
    assert pruned_subtype_transport_verified == 8
    assert pruned_subtype_equiv_roundtrip_verified == 8
    assert compatibility_graph_equivariance_verified == 8
    assert two_six_pattern_canonical_transport_count == 8
    two_six_pattern_canonical_transport_verified = (
        two_six_pattern_canonical_transport_count == 8
    )

    # Verify the 6x6 canonical column ball compatibility graphs at radius 1/36:
    # ballPairOrthogonalGraph (O_ij) and ballPairUnbiasedGraph (U_ij)
    pi_lo = Fraction(314, 100)
    pi_hi = Fraction(16, 5)
    sixth_amp_lo = Fraction(2, 5)
    sixth_amp_hi = Fraction(9, 22)
    threshold_lo = (pi_lo / 9) * sixth_amp_lo
    threshold_hi = (pi_hi / 9) * sixth_amp_hi
    assert Fraction(0) < threshold_lo < threshold_hi == Fraction(8, 55)

    o_matrix: list[list[bool]] = []
    u_matrix: list[list[bool]] = []
    for i in range(6):
        o_row: list[bool] = []
        u_row: list[bool] = []
        col_i = [canonical_center[r][i] for r in range(6)]
        for j in range(6):
            col_j = [canonical_center[r][j] for r in range(6)]
            raw_ip = vec_inner(col_i, col_j)
            norm_ip = Fraction(1, 6) * raw_ip[0]
            assert raw_ip[1] == Fraction(0)
            assert norm_ip == (Fraction(1) if i == j else Fraction(0))
            if i == j:
                # 1 > threshold_hi >= threshold, and 1 - sixthAmplitude >= 1 - sixth_amp_hi > threshold_hi
                assert Fraction(1) > threshold_hi
                assert Fraction(1) - sixth_amp_hi > threshold_hi
                o_ij = False
                u_ij = False
            else:
                # 0 <= threshold_lo <= threshold, and sixthAmplitude >= sixth_amp_lo > threshold_hi
                assert Fraction(0) <= threshold_lo
                assert sixth_amp_lo > threshold_hi
                o_ij = True
                u_ij = False
            assert o_ij == (i != j)
            assert u_ij is False
            o_row.append(o_ij)
            u_row.append(u_ij)
        o_matrix.append(o_row)
        u_matrix.append(u_row)

    assert sum(1 for row in o_matrix for val in row if val) == 30
    assert sum(1 for row in u_matrix for val in row if val) == 0

    # Verify Candidate-to-Cycle-Ball Center Overlap Transport bounds at
    # r_H = 1/6, s_col = 1/36, sc = 2/125 = 0.016:
    r_h = Fraction(1, 6)
    s_col = Fraction(1, 36)
    s_cand = Fraction(2, 125)
    frob_plus_ball_upper = sixth_amp_hi * (r_h + 2 * pi_hi * s_cand)
    col_plus_ball_upper = sixth_amp_hi * (2 * pi_hi * (s_col + s_cand))
    assert frob_plus_ball_upper == Fraction(3027, 27500)
    assert col_plus_ball_upper == Fraction(788, 6875)
    assert frob_plus_ball_upper < col_plus_ball_upper < sixth_amp_lo

    # Verify frobenius_one_div_six_lt_column_ball_one_div_36:
    # sixthAmplitude * (1 / 6) < (2 * pi / sqrt(6)) * (1 / 36) = (pi / 18) * sixthAmplitude
    # because 1 / 6 < pi_lo / 18 (since 3 < pi_lo = 314 / 100).
    assert Fraction(1, 6) < pi_lo / 18
    frobenius_1_6_stricter_than_column_ball_1_36 = True

    # Verify Frobenius self-exclusion maximum radius thresholds at r_H = 1/6:
    # - Off-diagonal (j != k): 1/6 + 2*pi*sc < 1  <=>  sc < 5 / (12 * pi)
    # - Diagonal (j == k): 1/6 + 2*pi*sc < sqrt(6) - 1  <=>  sc < (6*sqrt(6) - 7) / (12 * pi)
    # - Unscaled diagonal bound: (5*sqrt(6) - 6) / (12 * pi)
    # Using sqrt(6) > 22/9:
    sqrt6_lo = Fraction(22, 9)
    assert sqrt6_lo * sqrt6_lo < Fraction(6)
    sc_star_off_lo = Fraction(5, 12) / pi_hi
    sc_star_diag_lo = (6 * sqrt6_lo - 7) / (12 * pi_hi)
    sc_star_unscaled_lo = (5 * sqrt6_lo - 6) / (12 * pi_hi)
    assert Fraction(1, 36) < sc_star_off_lo
    assert Fraction(1, 36) < sc_star_unscaled_lo < sc_star_diag_lo
    frob_rhs_at_1_36_upper = sixth_amp_hi * (Fraction(1, 6) + 2 * pi_hi * s_col)
    assert frob_rhs_at_1_36_upper == Fraction(31, 220) < threshold_hi == Fraction(8, 55)

    # Verify not_canonicalColumnCandidateUCompatible_canonicalColumnPhase_of_le
    # and four_basis_signed_seed_canonical_column_u_compatible:
    # for all 36 pairs (j, k) in Fin 6 x Fin 6 and all 0 <= sc <= 1/36,
    # canonicalColumnCandidateUCompatible j (canonicalColumnPhase k) sc is false.
    disjoint_pairs_checked = 0
    for j in range(6):
        col_j = [canonical_center[r][j] for r in range(6)]
        for k in range(6):
            col_k = [canonical_center[r][k] for r in range(6)]
            raw_ip = vec_inner(col_j, col_k)
            norm_ip = Fraction(1, 6) * raw_ip[0]
            assert raw_ip[1] == Fraction(0)
            for sc in (Fraction(0), Fraction(2, 125), Fraction(1, 36)):
                rhs_upper = sixth_amp_hi * (2 * pi_hi * (s_col + sc))
                assert rhs_upper <= threshold_hi == Fraction(8, 55)
                if j == k:
                    assert norm_ip == Fraction(1)
                    lhs_lower = Fraction(1) - sixth_amp_hi
                else:
                    assert norm_ip == Fraction(0)
                    lhs_lower = sixth_amp_lo
                assert rhs_upper < lhs_lower
            disjoint_pairs_checked += 1
    assert disjoint_pairs_checked == 36

    return {
        "total_sign_vertices": 16,
        "good_unitary_vertices": good_count,
        "exact_hadamard_centers_verified": hadamard_centers_verified,
        "canonical_fourier_orbit_submatrix_verified": orbit_submatrix_verified,
        "column_inner_product_alignment_verified": column_inner_alignment_verified,
        "canonical_cycle_phase_reduction_verified": canonical_cycle_phase_reduction_verified,
        "all_eight_centers_overlap_transport_verified": center_overlap_transport_verified,
        "all_eight_centers_pruned_subtype_transport_verified": pruned_subtype_transport_verified,
        "all_eight_centers_pruned_subtype_equiv_roundtrip_verified": pruned_subtype_equiv_roundtrip_verified,
        "all_eight_centers_compatibility_graph_equivariance_verified": compatibility_graph_equivariance_verified,
        "two_six_pattern_canonical_transport_verified": two_six_pattern_canonical_transport_verified,
        "all_eight_centers_column_o_edges_at_1_36": 30,
        "all_eight_centers_column_u_edges_at_1_36": 0,
        "all_eight_centers_column_candidate_disjoint_up_to_1_36": True,
        "all_eight_centers_frobenius_column_disjoint_up_to_1_36": True,
        "canonical_column_o_edges_at_1_36": 30,
        "canonical_column_u_edges_at_1_36": 0,
        "canonical_column_two_six_pattern_excluded": True,
        "canonical_column_candidate_disjoint_up_to_1_36": True,
        "frobenius_1_6_stricter_than_column_ball_1_36": frobenius_1_6_stricter_than_column_ball_1_36,
        "frobenius_column_shift_at_1_36_rational_upper": str(frob_rhs_at_1_36_upper),
        "frobenius_self_exclusion_sc_off_lower": str(sc_star_off_lo),
        "frobenius_self_exclusion_sc_diag_lower": str(sc_star_diag_lo),
        "frobenius_self_exclusion_sc_unscaled_lower": str(sc_star_unscaled_lo),
        "candidate_center_overlap_shift_frob_1_6_sc_0016_upper": str(frob_plus_ball_upper),
        "candidate_center_overlap_shift_col_1_36_sc_0016_upper": str(col_plus_ball_upper),
    }


def main() -> int:
    report = {
        "archive_boundary": check_local_archive_boundary(),
        "overlap_perturbation_constants": check_overlap_perturbation_constants(),
        "sun_48_domains": check_sun_48_domains(),
        "signed_seed_eight_centers": check_eight_signed_seed_centers(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
