"""Test cheaper exact coefficient bounds against the original-ball contraction."""

from fractions import Fraction as Q
import json
import re

from continue_proofs_dec03 import t
from stage_remaining_group00_spectral_boxes import PILOT, quad, tangent


def run():
    scalars = (PILOT / "QuadraticNumeric.lean").read_text()
    budgets = json.loads(quad.RECEIPT.read_bytes())["seeds"]
    weights = json.loads(tangent.RECEIPT.read_bytes())["seeds"]
    atlas = tangent.read_atlas()
    x_den, x = quad.scaled_columns(tangent.read_normal_columns(
        tangent.MUB6 / "SeedAtlasFrozenFrameData.lean",
        tangent.MUB6 / "SeedAtlasFrozenBasisData.lean",
    ))
    x = quad.delta_columns(x)
    frame_bound = 1 + Q(1, 10**10)
    max_u = 1 + Q(1, 10**8)
    denominator = quad.WEIGHT_SCALE * quad.PROJECTION_SCALE
    findings = {}
    for seed in (2346, 2569, 2598, 2634):
        key = str(seed)
        data = budgets[key]
        values = re.search(rf"def seed{seed} : Entry := ⟨([^⟩]*)⟩", scalars, re.S)[1]
        r, _, tau, z_norm, _, res = map(Q, values.translate(str.maketrans("", "", "()\n")).split(","))
        u_den, stored = quad.integer_frame(seed, atlas)
        u = quad.delta_columns(stored)
        midpoint, width = quad.integer_weight(seed)
        inverse = weights[key]["left_inverse_numerators"]
        q = quad.apply_normal(x, data["quadratic_numerators"])
        q_den = x_den * quad.QUADRATIC_SCALE

        def frobenius(factors, phase_den):
            mid, err = quad.tensor_derivative(midpoint, width, inverse, factors)
            return quad.magnitude(mid, err, denominator * phase_den)

        pure = frobenius([u, u, u, u], u_den**4)
        mixed = frobenius([u, u, q], u_den**2 * q_den)
        quadratic = frobenius([q, q], q_den**2)
        quad_normal = frobenius([q, x], q_den * x_den)
        tangent_normal = frobenius([u, u, x], u_den**2 * x_den)
        q_norm = frame_bound * z_norm
        speed = max_u + r * q_norm
        j1, _, j2 = map(Q, data["mixed_and_normal_hessian_upper"])
        r4 = Q(data["projected_jet_norm_upper"][3])
        rate = (Q(1, 2048) + j1*r + j2*r**2/2
                + 16*frame_bound*(7*speed**3 + 15*speed*q_norm)*r**3/6
                + 56*frame_bound**2*tau)
        slack = tau - res - tau*rate
        f4 = 3*quadratic + 6*mixed + pure
        analytic_pure = 16*7*max_u**4
        analytic_mixed = 16*5*max_u**2*q_norm
        analytic_tangent_normal = 16*5*frame_bound*max_u**2
        analytic_quad_normal = 16*4*frame_bound*q_norm
        choices = {
            "fourth_plot_q_squared_only": 3*quadratic + 6*analytic_mixed + analytic_pure,
            "fourth_plot_two_q_terms": 3*quadratic + 6*mixed + analytic_pure,
            "fourth_plot_separate": f4,
            "normal_quadratic_tangent_analytic": quad_normal + analytic_tangent_normal,
            "normal_tangent_quadratic_analytic": tangent_normal + analytic_quad_normal,
            "normal_separate": quad_normal + tangent_normal,
        }
        fourth = min(v for k, v in choices.items() if k.startswith("fourth_"))
        normal = min(v for k, v in choices.items() if k.startswith("normal_"))
        margin = slack - (fourth-r4)*r**4/24 - (normal-j2)*tau*r**2/2
        findings[key] = {
            "old_margin": str(slack),
            "trial_margin": str(margin),
            "candidate_caps": {name: str(value) for name, value in choices.items()},
            "quartic_candidate_margin_with_exact_normal": str(slack - (fourth-r4)*r**4/24),
            "normal_candidate_margin_with_exact_quartic": str(slack - (normal-j2)*tau*r**2/2),
        }
        print(seed, [round(float(x), 7) for x in (f4, quad_normal+tangent_normal, margin)], flush=True)
    (t / "group00-separated-jet-bound-test.json").write_text(json.dumps(findings, indent=2)+"\n")


if __name__ == "__main__":
    run()
