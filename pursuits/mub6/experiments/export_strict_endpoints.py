"""Emit a kernel comparison of all published fourth-order discriminant endpoints, in source order."""

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path

from check_atlas_strictness import CHAR_ERROR, CHAR_SCALE, BOUND_SCALE, check, setup
from check_atlas_tangent_norms import read_atlas

EXPECTED = "ea9cd6fc24f40187d2deeedbf07d59ce4b56002e48d3165247c980c26ae1b96e"


def source():
    modes, matrices, orders = setup()
    weight = sum(abs(c) for _, c in modes)
    denominator = 120 * CHAR_ERROR.denominator * BOUND_SCALE**5
    if CHAR_ERROR.numerator != 1:
        raise ValueError("this representation requires a reciprocal character error")
    records = []
    scaled = []
    digest = hashlib.sha256()
    for i, seed in enumerate(read_atlas()):
        center, terms, tail, lower = check(seed, modes, matrices, orders)
        numerator = (
            (denominator // CHAR_SCALE) * center
            - (denominator // BOUND_SCALE) * sum(terms)
            - (CHAR_ERROR.denominator + 1) * tail
            - (denominator // CHAR_ERROR.denominator) * weight
        )
        if Fraction(numerator, denominator) != lower:
            raise ValueError(f"integer scaling failed for seed {i}")
        digest.update(
            json.dumps([i, center, terms, tail], separators=(",", ":")).encode() + b"\n"
        )
        records.append("⟨" + ",".join(map(str, [center, *terms, tail])) + "⟩")
        scaled.append(numerator)
    if (
        len(records) != 2775
        or digest.hexdigest() != EXPECTED
        or scaled.index(min(scaled)) != 2728
    ):
        raise ValueError("different source endpoints")
    lines = [
        "module",
        "",
        "public import Lean.Util.CollectAxioms",
        "public meta import Lean.Elab.Command",
        "",
        "/-! Exact final scalar comparisons for the 2,775 original Fourier discriminant estimates.",
        "oq_supports: mub6",
        "-/",
        "@[expose] public section",
        "set_option autoImplicit false",
        "set_option warningAsError true",
        "set_option maxRecDepth 32000",
        "set_option maxHeartbeats 0",
        "namespace QatlibOpenQuestions.MUB6.SeedAtlas.StrictEndpoints",
        "",
        "structure Endpoint where",
        "  center : Int",
        "  first : Nat",
        "  second : Nat",
        "  third : Nat",
        "  fourth : Nat",
        "  tail : Nat",
        "",
        "/-- All scalar lower bounds are represented relative to this positive common denominator. -/",
        f"def denominator : Int := 120*2^{5 * 40 + 29}",
        "",
        "/-- Clear the positive powers of two and the fifth factorial in the Fourier lower estimate. -/",
        "def numerator (s : Endpoint) : Int :=",
        "  120*2^179*s.center - 120*2^189*((s.first+s.second+s.third+s.fourth : Nat) : Int)",
        f"    - (2^29+1)*s.tail - 120*2^200*{weight}",
        "",
        f"def minimum : Int := {min(scaled)}",
        "def above (s : Endpoint) : Bool := decide (minimum ≤ numerator s)",
        "",
    ]
    groups = []
    for i in range(0, len(records), 32):
        name = f"group{i // 32}"
        groups.append(name)
        lines.extend(
            [
                f"def {name} : List Endpoint := [",
                "  " + ",\n  ".join(records[i : i + 32]) + "]",
                f"private theorem {name}_ok : {name}.all above = true := by decide +kernel",
                "",
            ]
        )
    lines.extend(
        [
            "/-- Fourth-order endpoint records in the original seed index order. -/",
            "def endpoints : List Endpoint := " + " ++ ".join([*groups, "[]"]),
            "",
            "theorem count : endpoints.length = 2775 := by decide +kernel",
            "",
            "private theorem checked : endpoints.all above = true := by",
            "  simp only [endpoints,List.all_append,"
            + ",".join(g + "_ok" for g in groups)
            + ",List.all_nil,Bool.and_self]",
            "",
            "def atSeed (i : Fin 2775) : Endpoint := endpoints[i.val]'(count.symm ▸ i.isLt)",
            "",
            "/-- One common strict half-unit bound for every complete scalar endpoint. -/",
            "theorem lower (i : Fin 2775) : denominator < 2*numerator (atSeed i) := by",
            "  have member : atSeed i ∈ endpoints := List.getElem_mem _",
            "  have h : minimum ≤ numerator (atSeed i) := of_decide_eq_true (List.all_eq_true.mp checked _ member)",
            "  have margin : denominator < 2*minimum := by decide +kernel",
            "  omega",
            "",
            "/-- Source seed 2728 attains the smallest of all 2775 certified endpoint values. -/",
            "theorem worst (i : Fin 2775) : numerator (atSeed 2728) ≤ numerator (atSeed i) := by",
            "  have eqn : numerator (atSeed 2728) = minimum := by decide +kernel",
            "  rw [eqn]",
            "  exact of_decide_eq_true (List.all_eq_true.mp checked _ (List.getElem_mem _))",
            "",
            "#print axioms lower",
            "#print axioms worst",
            "run_cmd do",
            "  for n in #[``lower,``worst] do",
            "    for ax in ← Lean.collectAxioms n do",
            '      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"',
            "end QatlibOpenQuestions.MUB6.SeedAtlas.StrictEndpoints",
            "",
        ]
    )
    return "\n".join(lines)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.parse_args().output.write_text(source())
