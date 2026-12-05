"""Replay the original 2346 contraction at the first cap's normal radius."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re

pursuit = Path(__file__).resolve().parents[1]
pilot = pursuit / "formalization/joint/MUB6Joint/PilotBox"
numeric = pilot / "QuadraticNumeric.lean"
frobenius = pilot / "FrobeniusBudget.lean"
fraction = r"\((-?\d+/\d+)\)"


def source_values():
    header = re.search(
        rf"^def seed2346 : Entry := ⟨{fraction}, {fraction}, {fraction},\s*{fraction},",
        numeric.read_text(),
        re.M,
    )
    derivatives = re.search(
        rf"^def seed2346 : Entry := update QuadraticNumeric.seed2346"
        rf" {fraction} {fraction} {fraction} {fraction} {fraction}$",
        frobenius.read_text(),
        re.M,
    )
    assert header and derivatives
    return tuple(map(Fraction, header.groups())), tuple(map(Fraction, derivatives.groups()))


def replay():
    (r, budget, original_tau, z), (second, third, fourth, jac_first, jac_second) = source_values()
    tau = Fraction(59, 50000)
    assert 0 < tau < original_tau and r > 0 and budget > 0
    x = 1 + Fraction(1, 10**10)
    curve = x * z
    speed = 1 + Fraction(1, 10**8) + r * curve
    rate_at_predictor = (Fraction(1, 2048) + jac_first * r + jac_second * r**2 / 2
                         + 16 * x * (7 * speed**3 + 15 * speed * curve) * r**3 / 6)
    rate = rate_at_predictor + 56 * x**2 * tau
    original_rate = rate_at_predictor + 56 * x**2 * original_tau
    fifth = 16 * (70 * speed**3 * curve + 10 * speed**5 + 75 * curve**2 * speed)
    residual = (r / 65536 + second * r**2 / 2 + third * r**3 / 6 + fourth * r**4 / 24
                + fifth * r**5 / 120)
    original_rate_margin = tau * (1 - original_rate) - residual
    margin = tau * (1 - rate) - residual
    phase_margin = budget - (curve * r**2 / 2 + x * tau + Fraction(1, 2**18) + r / 2**30)
    assert 0 <= rate < original_rate < 1 and residual > 0
    assert original_rate_margin < 0 < margin and phase_margin > 0
    return {
        "scope": "Exact scalar calibration at the first cap of original Fourier seed 2346",
        "kernel_verified": False,
        "sources": {p.relative_to(pursuit).as_posix(): sha256(p.read_bytes()).hexdigest()
                    for p in (numeric, frobenius)},
        "parameter_radius": str(r),
        "phase_budget": str(budget),
        "old_normal_radius": str(original_tau),
        "cap_normal_radius": str(tau),
        "rate_at_cap_radius": str(rate),
        "residual_at_predictor": str(residual),
        "self_mapping_margin_at_old_rate": str(original_rate_margin),
        "self_mapping_margin_at_cap_rate": str(margin),
        "phase_error_margin_at_cap_radius": str(phase_margin),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    args.receipt.write_text(json.dumps(replay(), indent=2) + "\n")
