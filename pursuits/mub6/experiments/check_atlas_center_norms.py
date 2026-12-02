"""Check the center-operator bound at every published seed with 26 Taylor terms and 34-bit tables."""

import argparse
from fractions import Fraction
import hashlib
import json
from math import factorial
from pathlib import Path

from check_atlas_tangent_norms import read_atlas
from check_seed_atlas_cap_rows import decode_dyadic


ORDER = 26
BITS = 34
SCALE = 2**BITS
EPS = Fraction(3, 2**35)
E0 = Fraction(1, 2**27)
K = 1 + Fraction(1, 10**9)


def rounded_phase(x):
    """Evaluate sum_{m<26} (ix)^m/m! backwards with one common denominator, then round half up."""
    a, b = x.numerator, x.denominator
    real, imag, den = 1, 0, 1
    for m in range(ORDER - 1, 0, -1):
        den *= m * b
        real, imag = den - a * imag, a * real
    return ((2 * SCALE * real + den) // (2 * den),
            (2 * SCALE * imag + den) // (2 * den))


def center_check(angles):
    if len(angles) != 36 or max(map(abs, angles)) > 4:
        raise ValueError("the uniform Taylor enclosure requires 36 source angles of modulus at most four")
    phases = [rounded_phase(-x) for x in angles]
    rows = [phases[i:i + 6] for i in range(0, 36, 6)]
    gram_sum = 0
    for a, left in enumerate(rows):
        for b, right in enumerate(rows):
            pairs = list(zip(left, right))
            real = sum(u*x + v*y for (u, v), (x, y) in pairs) - (6 * SCALE**2 if a == b else 0)
            imag = sum(u*y - v*x for (u, v), (x, y) in pairs)
            gram_sum += real**2 + imag**2
    omega = EPS * (1 + EPS) + EPS
    if Fraction(gram_sum, SCALE**4) + 1296 * omega**2 > E0**2:
        raise ValueError("the published center exceeds the e0OK threshold")
    return rows, gram_sum


def table_source(index, angles, rows, *, grouped):
    def entries(row):
        return "[" + ", ".join(row) + "]"
    ps = [entries([f"({p.numerator} / {p.denominator} : ℚ)" for p in angles[i:i+6]])
          for i in range(0, 36, 6)]
    zs = [entries([f"({x}, {y})" for x, y in row]) for row in rows]
    return f"""/-- Center {index} of the released atlas in its original radian coordinates. -/
def table : Tab where
  p := {BITS}
  nT := {ORDER}
  EUL := []
  EPL := {entries(zs)}
  PqL := {entries(ps)}
  epsU := 0
  epsP := {EPS.numerator}/{EPS.denominator}

{"" if grouped else "private "}theorem residual : e0OK table ({E0.numerator}/{E0.denominator}) = true := by decide +kernel
"""


def bound_source(binder, center, checked):
    return f"""/-- The normalized center operator on every complex vector. -/
theorem bound {binder}(z : I6 → ℂ) :
    cnorm (Qop ((1/(2*Real.pi)) • Pmat {center}) z) ≤ ({K.numerator}/{K.denominator} : ℝ) * cnorm z := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    opnorm_sound (K := ({K.numerator}/{K.denominator} : ℚ)) {checked} (by decide +kernel) (by decide +kernel) z

#print axioms bound
run_cmd do
  for ax in ← Lean.collectAxioms ``bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
"""


def write_module(directory, name, declarations, dependencies=("KernelAtlas.E0K",)):
    imports = "\n".join("import " + n for n in (*dependencies, "Lean.Util.CollectAxioms"))
    source = f"""{imports}

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.CenterNorm.{name}
open NoFourMUBs.StageC NoFourMUBs.KernelAtlas Hadamard6

{declarations.rstrip()}
end MUB6Joint.CenterNorm.{name}
"""
    directory.mkdir(parents=True, exist_ok=True)
    (directory / f"{name}.lean").write_text(source)


def write_group(directory, index, records):
    name = f"Group{index:03}"
    parts = [f"namespace Seed{i:04}\n{table}\nend Seed{i:04}" for i, table in records]
    values = ",\n   ".join(f"⟨Seed{i:04}.table, Seed{i:04}.residual⟩" for i, _ in records)
    parts.append(f"""/-- Twenty-five consecutive source records with their checked residuals. -/
def centers : Fin 25 → {{t : Tab // e0OK t ({E0.numerator}/{E0.denominator}) = true}} :=
  ![{values}]""")
    write_module(directory, name, "\n\n".join(parts))


def write_whole(directory):
    groups = [f"Group{i:03}" for i in range(111)]
    values = ",\n   ".join(group + ".centers" for group in groups)
    assembly = f"""/-- The 111 blocks of 25 published centers, in release order. -/
def centers (k : Fin 2775) : {{t : Tab // e0OK t ({E0.numerator}/{E0.denominator}) = true}} :=
  let groups : Fin 111 → Fin 25 → {{t : Tab // e0OK t ({E0.numerator}/{E0.denominator}) = true}} :=
    ![{values}]
  groups (Fin.ofNat 111 (k.val / 25)) (Fin.ofNat 25 k.val)
"""
    bound = bound_source("(k : Fin 2775) ", "(centers k).val.pq", "(centers k).property")
    write_module(directory, "Whole", assembly + "\n" + bound,
                 ["MUB6Joint.CenterNorm." + group for group in groups])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="emit the selected kernel check or all 111 blocks and their consumer")
    parser.add_argument("--seed", type=int, choices=range(2775), metavar="0..2774")
    args = parser.parse_args()
    if (Fraction(4, ORDER + 1) > Fraction(1, 2)
            or Fraction(2 * 4**ORDER, factorial(ORDER)) + Fraction(1, SCALE) > EPS
            or 1 + E0 / 4 > K**2):
        raise ValueError("inconsistent uniform Taylor or operator-norm bounds")
    seeds = read_atlas()
    if len(seeds) != 2775:
        raise ValueError("unexpected number of source records")
    selected = range(len(seeds)) if args.seed is None else [args.seed]
    digest = hashlib.sha256()
    worst_sum, worst_seed = -1, None
    group = []
    for i in selected:
        angles = [decode_dyadic(term) for term in seeds[i]["P"]]
        rows, gram_sum = center_check(angles)
        digest.update(json.dumps([i, rows, gram_sum], separators=(",", ":")).encode("ascii") + b"\n")
        if gram_sum > worst_sum:
            worst_sum, worst_seed = gram_sum, i
        if args.lean:
            table = table_source(i, angles, rows, grouped=args.seed is None)
            if args.seed is not None:
                write_module(args.lean, f"Seed{i:04}", table + "\n" + bound_source("", "table.pq", "residual"))
            else:
                group.append((i, table))
                if len(group) == 25:
                    write_group(args.lean, i // 25, group)
                    group.clear()
    if args.lean and args.seed is None:
        write_whole(args.lean)
    print(json.dumps({"seeds": len(selected), "entries": 36 * len(selected),
                      "worst_gram_seed": worst_seed, "worst_gram_sum": worst_sum,
                      "sha256": digest.hexdigest(), "operator_bound": str(K)}, indent=2))


if __name__ == "__main__":
    main()
