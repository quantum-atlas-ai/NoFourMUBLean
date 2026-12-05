"""Find an exact Frobenius alternative for the high-order interval operators."""

from fractions import Fraction as Q
import json
import re

from continue_proofs_dec03 import t
from stage_remaining_group00_spectral_boxes import PILOT, quad, tangent, source_boxes


def run():
    scalar_inputs = (PILOT / "QuadraticNumeric.lean").read_text()
    budgets = json.loads(quad.RECEIPT.read_bytes())["seeds"]
    frame_inputs = json.loads(tangent.RECEIPT.read_bytes())["seeds"]
    atlas = tangent.read_atlas()
    normal_scale, normal = quad.scaled_columns(tangent.read_normal_columns(
        tangent.MUB6 / "SeedAtlasFrozenFrameData.lean",
        tangent.MUB6 / "SeedAtlasFrozenBasisData.lean",
    ))
    normal = quad.delta_columns(normal)
    x = 1 + Q(1, 10**10)
    u = 1 + Q(1, 10**8)
    results = {}
    for seed in (2346, 2569, 2598, 2634):
        key = str(seed)
        data = budgets[key]
        fields = re.search(rf"def seed{seed} : Entry := ⟨([^⟩]*)⟩", scalar_inputs, re.S)[1]
        r, budget, tau, z_norm, _, _ = map(Q, fields.translate(str.maketrans("", "", "()\n")).split(","))
        boxes = source_boxes(seed, data, atlas, normal_scale, normal, frame_inputs[key])
        def cap(name):
            box = boxes[name]
            return quad.magnitude(box["midpoint_numerators"], box["box_width_numerators"], box["midpoint_scale"])
        one, two, three, four = map(Q, data["projected_jet_norm_upper"])
        j1, _, j2 = map(Q, data["mixed_and_normal_hessian_upper"])
        alt = {name: cap(name) for name in
               ("cubic_residual", "quartic_residual", "mixed_derivative", "quadratic_derivative")}
        q = x*z_norm
        speed = u+r*q

        def check(c3, c4, k1, k2):
            rate = Q(1,2048)+k1*r+k2*r**2/2+16*x*(7*speed**3+15*speed*q)*r**3/6+56*x**2*tau
            res = one*r + two*r**2/2 + c3*r**3/6 + c4*r**4/24
            res += 16*(70*speed**3*q+10*speed**5+75*q*q*speed)*r**5/120
            assert x*z_norm*r**2/2 + x*tau + Q(1,2**18) + r*Q(1,2**30) < budget
            return {"rate":str(rate), "residual":str(res), "positive_self_mapping_slack":str(tau-res-rate*tau)}

        selected = check(three, alt["quartic_residual"], j1, alt["quadratic_derivative"])
        assert Q(selected["positive_self_mapping_slack"]) > 0
        results[key] = {"frobenius_bounds": {k:str(v) for k,v in alt.items()}, "selected":selected,
            "all": check(alt["cubic_residual"], alt["quartic_residual"], alt["mixed_derivative"],
                         alt["quadratic_derivative"])}
        print(seed, {k:float(v) for k,v in alt.items()},float(Q(selected["positive_self_mapping_slack"])),flush=True)
    (t/"group00-combined-frobenius-box-probe.json").write_text(json.dumps(results, indent=2)+"\n")


if __name__ == "__main__":
    run()
