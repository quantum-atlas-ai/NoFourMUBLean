"""Export exact rational affine predictors and their error budgets for the first T1/T3 caps."""

from fractions import Fraction as Q
from math import ceil, isqrt

from atlas_affine_transfers import ldl, matmul, read_dyadic


def freeze(cap, witness, d, f, remainder):
    """Round coefficients, charge every rounding interval, and factor the rational majorant."""
    import wholeball as arb_bounds
    from flint import arb

    pred = []
    rounding = arb(0)
    for i in range(f.nrows()):
        row = []
        for coefficient in [*[f[i, j] for j in range(4)], d[i, 0]]:
            mid = float(coefficient.mid())
            row.append(Q.from_float(mid))
            # Every homogeneous coordinate has magnitude at most one. The L1
            # sum over all entries bounds the Euclidean length of the error.
            rounding += abs(coefficient - arb(mid))
        pred.append(row)
    total = arb_bounds.upper(remainder + rounding)
    budget = Q(ceil(Q.from_float(total) * 10**6) + 1, 10**6)
    scale = 1 - budget
    k = [[x / scale for x in row] for row in pred]
    lam = read_dyadic(witness.get("lambda", witness.get("lambda_"))) / scale**2
    mu = read_dyadic(witness["mu"]) / scale**2
    s = (1 + read_dyadic(witness["s"]) / scale**2) / 2
    v, h = cap["v"], read_dyadic(cap["h"])
    if not (0 < budget < 1 and 0 <= s < 1 and mu >= 0):
        raise ValueError("insufficient certified margin for this rounding budget")
    if any(witness.get("multiplier_vec", [0] * 4)):
        raise ValueError("only the two fixed scalar witnesses are supported")
    den = 2**64
    m = mu * den / isqrt(sum(val**2 for val in v) * den**2)
    gram = matmul(list(zip(*k)), k)
    matrix = [[-val for val in row] for row in gram]
    for i in range(4):
        matrix[i][i] += lam
        matrix[i][4] -= m * v[i] / 2
        matrix[4][i] -= m * v[i] / 2
    matrix[4][4] += s - lam + m * h
    rows, pivots = ldl(matrix)
    return {
        "predictor": pred,
        "scaled": k,
        "factorRows": rows,
        "pivots": pivots,
        "normal": [*v, -h],
        "budget": budget,
        "sphereMultiplier": lam,
        "capMultiplier": m,
        "normBound": s,
        "rounding_upper": arb_bounds.upper(rounding),
        "total_error_upper": total,
    }


def predictor_grams(kind, model, tr, cap):
    import cap_t3
    import cap_weighted
    import caps
    import patches

    if kind == "T3":
        data = cap_t3.prepare_cap(model, tr, cap)
        return {
            "T3": freeze(
                cap,
                cap["t3_parameter"],
                data["parameter_d"],
                data["parameter_F"],
                data["parameter_error"],
            ),
            "T3Distance": freeze(
                cap,
                cap["t3_distance"],
                data["distance_d"],
                data["distance_F"],
                data["distance_error"],
            ),
        }
    if cap["mode"] != "polynomial" or tr.linear or not cap["weighted_target"]:
        raise ValueError("expected the polynomial weighted T1 pilot")
    _, _, centre, delta2 = caps.cap_geometry(cap, model["r"])
    hc = patches.tensor_at(tr.AH, centre)
    d = (tr.a0 - hc * centre / 2) / tr.target_r
    f = (tr.B0 + hc) * (model["r"] / tr.target_r)
    eps = tr.hnorm * delta2 / 2 + cap_weighted.target_bounds(tr)["T0"]
    return {"T1": freeze(cap, cap, d, f, eps / tr.target_r)}


def orientation_predictors(model, tr, cap):
    import caps
    import patches as p
    import wholeball as z
    from flint import arb, arb_mat

    _, _, c, delta2 = caps.cap_geometry(cap, model["r"])
    delta = delta2.sqrt()
    qc = model["Q0"] + model["U"] * c + p.tensor_at(model["H2"], c) * c / 2
    dc = model["U"] + p.tensor_at(model["H2"], c)
    out = []
    for side in tr.sides:
        f, grad = p.psi_gradient(side["S"] * qc)
        rb = side["R"] * dc
        lin = grad * rb
        linear = lin.transpose() * (side["sg"] * model["r"])
        const = side["sg"] * (f - (lin * c)[0, 0])
        hrow = grad * side["RH"]
        hessian = arb_mat([[hrow[0, 4 * i + j] for j in range(4)] for i in range(4)])
        eg = (
            p.matrix_norm(hessian) * delta2 / 2
            + p.matrix_norm(grad * side["RX"]) * model["tau"]
        )
        ep = side["hn"] * delta2 / 2 + side["xn"] * model["tau"]
        phase_d = p.matrix_norm(rb) * delta + ep
        err = eg + 36 * phase_d**2
        linear_coeffs = []
        c_mid = float(const.mid())
        rounding = abs(const - arb(c_mid))
        for i in range(4):
            m = float(linear[i, 0].mid())
            linear_coeffs.append(Q.from_float(m))
            rounding += abs(linear[i, 0] - arb(m))
        total = z.upper(err + rounding)
        budget = Q(ceil(Q.from_float(total) * 10**6) + 1, 10**6)
        margin = Q.from_float(c_mid) - budget - sum(map(abs, linear_coeffs))
        if margin <= 0:
            raise ValueError("orientation box too weak")
        out.append(
            {
                "coefficients": linear_coeffs,
                "constant": Q.from_float(c_mid),
                "error": budget,
                "margin": margin,
                "rounding_upper": z.upper(rounding),
                "total_error_upper": total,
            }
        )
    return out


def lean_source(records, orientations):
    def lit(x):
        q = Q(x)
        return (
            str(q.numerator)
            if q.denominator == 1
            else f"({q.numerator}/{q.denominator})"
        )

    def vec(vs):
        return "![" + ", ".join(lit(x) for x in vs) + "]"

    def matrix(rows):
        return "![" + ",\n    ".join(vec(row) for row in rows) + "]"

    out = [
        "module",
        "",
        "public import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer",
        "",
        "/-!",
        "# Exact affine predictors on two nonlinear seed-atlas caps",
        "",
        "oq_supports: mub6",
        "",
        "Source-bound constants are generated by `replay_first_corner_transfers.py`.",
        "Uniform nonlinear Taylor errors and branch identification are separate obligations.",
        "-/",
        "",
        "public section",
        "",
        "namespace QatlibOpenQuestions.OpenQuestions.MUB6.AtlasFirstCornerPredictors",
        "",
        "open AtlasAffineTransfer",
        "open Finset",
        "",
        "/-- A perturbed prediction lies in the open unit ball whenever its normalized",
        "    residual is also inside that ball and its scaled affine prediction is inside. -/",
        "theorem with_residual {outputs : ℕ} (k : Fin outputs → Fin 5 → ℚ) (b : ℚ) (p : Fin outputs → Fin 5 → ℚ)",
        "    (hb : 0 < b ∧ b < 1) (hp : ∀ r i, p r i = (1-b)*k r i)",
        "    (z : Fin 5 → ℝ) (δ : Fin outputs → ℝ)",
        "    (hk : ∑ r, (∑ i, (k r i : ℝ)*z i)^2 < 1) (hδ : ∑ r, (δ r)^2 < 1) :",
        "    ∑ r, ((∑ i, (p r i : ℝ)*z i) + (b : ℝ)*δ r)^2 < 1 := by",
        "  have ht : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.1.le",
        "  have ht' : (b : ℝ) ≤ 1 := by exact_mod_cast hb.2.le",
        "  have eqr (r : Fin outputs) : (∑ i, (p r i : ℝ)*z i) =",
        "      (1 - (b : ℝ))*(∑ i, (k r i : ℝ)*z i) := by",
        "    rw [Finset.mul_sum]",
        "    apply Finset.sum_congr rfl",
        "    intro i _",
        "    rw [hp, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, mul_assoc]",
        "  simp_rw [eqr]",
        "  exact interpolate_inside_dim _ _ ht ht' hk hδ",
        "",
    ]
    for name, rec in records.items():
        nout = len(rec["predictor"])
        out.extend([f"namespace First{name}", ""])
        for key, n in [("predictor", nout), ("scaled", nout), ("factorRows", 5)]:
            out.extend(
                [
                    f"/-- Rational {key} for the first {name} cap. -/",
                    f"def {key} : Fin {n} → Fin 5 → ℚ :=\n  {matrix(rec[key])}",
                    "",
                ]
            )
        for key in ["pivots", "normal"]:
            out.extend(
                [
                    f"/-- Rational {key} for the first {name} cap. -/",
                    f"def {key} : Fin 5 → ℚ := {vec(rec[key])}",
                    "",
                ]
            )
        for key in ["budget", "sphereMultiplier", "capMultiplier", "normBound"]:
            out.extend(
                [
                    f"/-- Rational {key} for the first {name} cap. -/",
                    f"def {key} : ℚ := {lit(rec[key])}",
                    "",
                ]
            )
        out.extend(
            [
                "/-- The literal Gram factorization and perturbation budget. -/",
                "theorem check : GramCheckDim scaled factorRows pivots normal capMultiplier sphereMultiplier normBound ∧",
                "    (0 < budget ∧ budget < 1) ∧ (∀ r i, predictor r i = (1-budget)*scaled r i) := by",
                "  decide +kernel",
                "",
                "/-- Every normalized target prediction throughout this cap remains interior under",
                "    a perturbation smaller in Euclidean length than the explicit rational budget. -/",
                "theorem perturbed_inside (z : Fin 5 → ℝ) (hunit : ∑ i, (z i)^2 = 2) (hone : z 4 = 1)",
                f"    (hcap : 0 ≤ ∑ i, (normal i : ℝ)*z i) (δ : Fin {nout} → ℝ) (hδ : ∑ r, (δ r)^2 < 1) :",
                "    ∑ r, ((∑ i, (predictor r i : ℝ)*z i) + (budget : ℝ)*δ r)^2 < 1 :=",
                "  with_residual scaled budget predictor check.2.1 check.2.2 z δ",
                "    (transfer_of_rat_dim _ _ _ _ _ _ _ check.1 z hunit hone hcap) hδ",
                "",
                f"end First{name}",
                "",
            ]
        )
    out.extend(
        """
/-- An affine side signature with bounded scalar error retains its sign throughout the sphere. -/
theorem signed_lower (a : Fin 4 → ℚ) (c e m : ℚ) (hcoef : m + e + ∑ i, |a i| < c)
    (x : Fin 4 → ℝ) (hunit : ∑ i, (x i)^2 = 1) (η : ℝ) (herr : |η| ≤ (e : ℝ)) :
    (m : ℝ) < (c : ℝ) + (∑ i, (a i : ℝ)*x i) + η := by
  have hcoef' : (m : ℝ) + (e : ℝ) + ∑ i, |(a i : ℝ)| < (c : ℝ) := by exact_mod_cast hcoef
  have hbox (i : Fin 4) : |x i| ≤ 1 := by
    apply (sq_le_one_iff_abs_le_one _).mp
    rw [← hunit]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hstep (i : Fin 4) : -|(a i : ℝ)| ≤ (a i : ℝ) * x i := by
    have hb : |(a i : ℝ) * x i| ≤ |(a i : ℝ)| := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbox i) (abs_nonneg (a i : ℝ))
    exact (abs_le.mp hb).1
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
  rw [Finset.sum_neg_distrib] at hsum
  have hη := (abs_le.mp herr).1
  linarith
""".strip("\n").splitlines()
    )
    for index, side in enumerate(orientations):
        name = ("RightSide", "TransposedLowerSide")[index]
        out.extend(
            [
                "",
                f"namespace FirstT1.{name}",
                "",
                "/-- Rational coefficients of the signed affine side signature. -/",
                f"def slope : Fin 4 → ℚ := {vec(side['coefficients'])}",
                "",
                "/-- Signed affine signature at the origin. -/",
                f"def constant : ℚ := {lit(side['constant'])}",
                "",
                "/-- The allowed absolute Taylor and coefficient-rounding error. -/",
                f"def budget : ℚ := {lit(side['error'])}",
                "",
                "/-- Positivity with a uniform rational lower bound on the actual cap, conditional on the error bound. -/",
                "theorem positive (x : Fin 4 → ℝ) (hunit : ∑ i, (x i)^2 = 1)",
                "    (η : ℝ) (herr : |η| ≤ (budget : ℝ)) :",
                "    ((796/100 : ℚ) : ℝ) < (constant : ℝ) + (∑ i, (slope i : ℝ)*x i) + η :=",
                "  signed_lower slope constant budget (796/100) (by decide +kernel) x hunit η herr",
                "",
                f"end FirstT1.{name}",
                "",
            ]
        )
    out.append("end QatlibOpenQuestions.OpenQuestions.MUB6.AtlasFirstCornerPredictors")
    return "\n".join(out) + "\n"
