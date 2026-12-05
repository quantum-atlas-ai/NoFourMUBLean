"""Prepare the original closed-ball analytic chains for the other three Group00 seeds."""

from fractions import Fraction
import json
import re

from stage_remaining_group00_spectral_boxes import PILOT, quad
from replay_remaining_group00_continuations import PILOT as RELATIVE, SEEDS, TO


def install(path, content):
    if path.exists():
        if path.read_text() != content:
            raise ValueError(f"candidate already differs at {path}")
    else:
        with path.open("x") as stream:
            stream.write(content)


def render(source, seed, replacements):
    source = re.sub(r"(?<=[A-Za-z])2346\b|\b2346\b", str(seed), source)
    for old, new in replacements.items():
        if old not in source:
            raise ValueError(f"expected formula {old!r} in seed {seed}")
        source = source.replace(old, new)
    return source


def stage():
    budgets = json.loads(quad.RECEIPT.read_bytes())["seeds"]
    old = budgets["2346"]
    originals = ("CenterJets", "SecondBinding", "MixedBinding", "CubicBinding",
                 "QuarticBinding", "JacobianBinding", "PhysicalBall", "CertifiedBallJets")
    sources = {name: (PILOT / f"{name}2346.lean").read_text() for name in originals}
    for idx, seed in SEEDS:
        data = budgets[str(seed)]
        first, second, third, fourth = data["projected_jet_norm_upper"]
        mixed, _, normal_second = data["mixed_and_normal_hessian_upper"]
        assert first == old["projected_jet_norm_upper"][0]
        midpoint = data["midpoint_spectral_bounds"]["cubic_residual"]
        width = str(Fraction(third) - Fraction(midpoint))
        assert Fraction(width) >= 0
        mid, dev = (value.replace("/", " / ") for value in (midpoint, width))
        mid_dev = f"({mid}) + ({dev})"
        cubic_sum = f"{midpoint} + {width}"
        templates = {
            "CenterJets": {},
            "SecondBinding": {"3/65536": second},
            "MixedBinding": {"1378961/65536": mixed},
            "CubicBinding": {"(12968427 / 32768) + (1 / 16384)": mid_dev},
            "QuarticBinding": {"9993991/32768": fourth},
            "JacobianBinding": {"3352213/16384": normal_second},
            "PhysicalBall": {"990943/65536": data["normal_quadratic_norm_upper"],
                             "3/65536": second, "12968429/32768": third,
                             "9993991/32768": fourth, "1378961/65536": mixed,
                             "3352213/16384": normal_second},
            "CertifiedBallJets": {"3/65536": second, "12968427/32768 + 1/16384": cubic_sum,
                                   "9993991/32768": fourth, "1378961/65536": mixed,
                                   "3352213/16384": normal_second},
        }
        for name, replacements in templates.items():
            output = render(sources[name], seed, replacements)
            install(PILOT / f"{name}{seed}.lean", output)

        bridge = TO / RELATIVE / "CertifiedActual2346.lean"
        output = render(bridge.read_text(), seed, {".mapMatrix (chart 0)": f".mapMatrix (chart {idx})"})
        install(bridge.with_name(f"CertifiedActual{seed}.lean"), output)
        print(seed, first, second, third, fourth, mixed, normal_second, flush=True)


if __name__ == "__main__":
    stage()
