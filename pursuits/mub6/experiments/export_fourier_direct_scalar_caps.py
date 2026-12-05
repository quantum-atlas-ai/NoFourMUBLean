"""Generate Lean scalar and projection checks at all 97 published Fourier radii."""

import argparse
from fractions import Fraction as Q
import gzip
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

from export_fourier_wholeball_scalar_rows import bounds, published_indices

pursuit = Path(__file__).resolve().parents[1]
prefix = "QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures"
modules = "MUB6Joint.PilotBox.DirectScalarCaps"
scalar_file = pursuit / "notes/fourier-97-wholeball-scalar-witnesses.json.gz"
tangent_file = pursuit / "notes/fourier-97-physical-tangent-inputs.json.gz"
quadratic_file = pursuit / "notes/fourier-93-direct-jet-scalar-inputs.json"
pilot_file = pursuit / "notes/fourier-group00-quadratic-replay.json"
pilot_projection = pursuit / "notes/fourier-group00-tangent-residuals.json"
linear = json.loads(gzip.decompress(tangent_file.read_bytes()))["seeds"]
scalar = {row["seed_index"]: bounds(row) for row in json.loads(gzip.decompress(scalar_file.read_bytes()))}


def frac(q):
    return f"({q.numerator}/{q.denominator})"


def stage_entry(i, group, jet):
    indices = linear[str(i)]
    inv = indices["left_inverse_numerators"]
    den = indices["left_inverse_denominator"]
    assert len(inv) == 21 and all(len(row) == 30 for row in inv) and den == 65536
    sq = Q(indices["inverse_squared"])
    assert sq == Q(sum(x*x for row in inv for x in row), den*den)
    cap = isqrt(sq.numerator // sq.denominator)
    cap += sq != cap*cap
    assert (cap-1)**2 < sq <= cap**2 and cap > 0

    r, budget = scalar[i]["r"], scalar[i]["budget"]
    z, tau = Q(jet["normal_quadratic_norm_upper"]), Q(jet["tau"])
    first, second, third, fourth = map(Q, jet["projected_jet_norm_upper"])
    assert first == Q(1, 65536)
    tangent_den = max(16, cap) * 65536
    assert Q(indices["tangent_residual_squared"]) * tangent_den**2 <= 1
    assert Q(cap, tangent_den) <= first
    mixed, _, jac = map(Q, jet["mixed_and_normal_hessian_upper"])
    x = 1 + Q(1, 10**10)
    curve = x*z
    speed = 1 + Q(1, 10**8) + r*curve
    j3 = cap*x*(7*speed**3+15*speed*curve)
    j5 = cap*(70*speed**3*curve+10*speed**5+75*curve**2*speed)
    rate = Q(1,2048)+mixed*r+jac*r**2/2+j3*r**3/6+Q(7,2)*cap*x*x*tau
    residual = first*r+second*r**2/2+third*r**3/6+fourth*r**4/24+j5*r**5/120
    margin = tau*(1-rate)-residual
    phase = budget-(curve*r**2/2+x*tau+Q(1,2**18)+r*Q(1,2**30))
    assert 0 <= rate < 1 and margin > 0 and phase == Q(jet["phase_margin"]) and phase > 0, (i, margin)
    table = ",\n    ".join("![" + ", ".join(map(str, row)) + "]" for row in inv)
    lean = f"""
/-- Original dyadic left projection numerator for seed {i}. -/
def inv{i} : Inverse := Matrix.of ![
    {table}]

/-- The exact operator bound for the same original projection. -/
theorem project{i} (v : EuclideanSpace ℝ (Fin 30)) :
    ‖Matrix.toEuclideanLin (TangentDefect.leftMatrix inv{i}) v‖ ≤ {cap} * ‖v‖ :=
  TangentProjectionCap.norm_le inv{i} {cap} (by decide +kernel) v

/-- Whole-ball scalar entry at the original radius and phase budget for seed {i}. -/
def entry{i} : QuadraticNumeric.Entry :=
  let r : ℚ := {frac(r)}
  let z : ℚ := {frac(z)}
  let tau : ℚ := {frac(tau)}
  let x : ℚ := 1 + 1/10^10
  let q := x*z
  let speed := 1 + 1/10^8 + r*q
  let j3 := {cap}*x*(7*speed^3+15*speed*q)
  let j5 := {cap}*(70*speed^3*q+10*speed^5+75*q^2*speed)
  ⟨r, {frac(budget)}, tau, z,
    1/2048 + {frac(mixed)}*r + {frac(jac)}*r^2/2 + j3*r^3/6 + (7/2)*{cap}*x^2*tau,
    {frac(first)}*r + {frac(second)}*r^2/2 + {frac(third)}*r^3/6 +
      {frac(fourth)}*r^4/24 + j5*r^5/120⟩

/-- The checked scalar inequalities preserve the released radius and phase budget for seed {i}. -/
theorem atPub{i} : (QuadraticScalars.ofDirect entry{i}).passes = true ∧
    (QuadraticScalars.ofDirect entry{i}).r = {group}.seed{i}.radius ∧
    (QuadraticScalars.ofDirect entry{i}).budget = {group}.seed{i}.normal :=
  ⟨QuadraticScalars.passes _ (by unfold QuadraticNumeric.Entry.Valid; decide +kernel), rfl, rfl⟩

#print axioms atPub{i}
"""
    return lean, {
        "integer_projection_cap": cap, "physical_tangent_residual_upper": str(Q(1, tangent_den)),
        "projected_first_jet_upper": str(first), "self_mapping_margin": str(margin),
        "phase_margin": str(phase),
    }


def generate(destination):
    data = json.loads(quadratic_file.read_bytes())["seeds"]
    assert len(data) == 93
    for seed, record in data.items():
        matrix = linear[seed]["left_inverse_numerators"]
        digest = sha256(json.dumps(matrix, separators=(",", ":")).encode()).hexdigest()
        assert record["inverse_matrix_sha256"] == digest
    pilot = json.loads(pilot_file.read_bytes())
    pilot_linear = json.loads(pilot_projection.read_bytes())["seeds"]
    assert sha256(pilot_projection.read_bytes()).hexdigest() == pilot["tangent_receipt_sha256"]
    for i, jet in pilot["seeds"].items():
        assert pilot_linear[i]["left_inverse_numerators"] == linear[i]["left_inverse_numerators"]
        data[i] = {"bounds": jet}
    ids = published_indices()
    assert len(ids) == 97 and ids[4] == 2649
    assert set(map(int, data)) == set(ids)
    verified, generated = {}, {}
    for pos in range(0, len(ids), 4):
        current = ids[pos:pos+4]
        group = f"Group{pos//4:02}"
        module = f"{modules}.{group}"
        output = [f"""import MUB6Joint.PilotBox.QuadraticScalars
import MUB6Joint.PilotBox.TangentProjectionCap
import {prefix}.{group}
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace {module}
open QatlibOpenQuestions.MUB6.FourierSeedReuse TangentArithmetic
"""]
        audit = []
        for i in current:
            entry, record = stage_entry(i, group, data[str(i)]["bounds"])
            verified[i] = record
            output.append(entry)
            audit.extend((f"``project{i}", f"``atPub{i}"))
        output.append(f"""
run_cmd do
  for decl in #[{', '.join(audit)}] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"

end {module}
""")
        relative = Path(*module.split(".")).with_suffix(".lean")
        out = destination / relative
        out.parent.mkdir(parents=True, exist_ok=True)
        payload = "\n".join(output).encode()
        out.write_bytes(payload)
        generated[relative.as_posix()] = sha256(payload).hexdigest()
    return {
        "scope": "Original radii, phase-error budgets and exact integer bounds for the physical left projections.",
        "kernel_verified": False,
        "inputs": {p.name: sha256(p.read_bytes()).hexdigest()
                   for p in (scalar_file, tangent_file, quadratic_file, pilot_file, pilot_projection)},
        "seeds": verified,
        "lean_source_sha256": generated,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="root for the generated Lean module tree")
    parser.add_argument("receipt", type=Path, help="path for the external exact-arithmetic receipt")
    args = parser.parse_args()
    receipt = generate(args.destination)
    args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
