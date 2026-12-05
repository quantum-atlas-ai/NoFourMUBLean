"""Check exact whole-ball scalar margins using each physical projection's smallest integer cap."""
from fractions import Fraction as Q
import gzip
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import sys
from time import sleep

from continue_proofs_dec03 import build, t

repository = t.parent / "mub6-fourier-sc175-20261204"
pursuit = repository / "pursuits/mub6"
sys.path.insert(0, str(pursuit / "experiments"))
from export_fourier_wholeball_scalar_rows import bounds, published_indices

project = t / "group00-geometry-qa"
prefix = "QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures"
modules = "MUB6Joint.PilotBox.DirectScalarCaps"
scalar_file = pursuit / "notes/fourier-97-wholeball-scalar-witnesses.json.gz"
tangent_file = pursuit / "notes/fourier-97-physical-tangent-inputs.json.gz"
quadratic_file = t / "published-fourier-original-wholeball-quadratic-preflight-dec05.json"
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
    return lean, {"integer_projection_cap": cap, "self_mapping_margin": str(margin),
                  "phase_margin": str(phase)}


def stage():
    data = json.loads(quadratic_file.read_bytes())["seeds"]
    pilot = json.loads(pilot_file.read_bytes())
    pilot_linear = json.loads(pilot_projection.read_bytes())["seeds"]
    assert sha256(pilot_projection.read_bytes()).hexdigest() == pilot["tangent_receipt_sha256"]
    for i, jet in pilot["seeds"].items():
        assert pilot_linear[i]["left_inverse_numerators"] == linear[i]["left_inverse_numerators"]
        data[i] = {"bounds": jet}
    ids = published_indices()
    assert len(ids) == 97 and ids[4] == 2649
    verified, builds = {}, []
    for pos in range(0, len(ids), 4):
        current = ids[pos:pos+4]
        if not all(str(i) in data for i in current):
            continue
        group = f"Group{pos//4:02}"
        module = f"{modules}.{group}"
        lean_input = Path(*prefix.split(".")) / f"{group}.lean"
        source = (repository / lean_input).read_bytes()
        dest = project / lean_input
        dest.parent.mkdir(parents=True, exist_ok=True)
        if dest.is_file():
            assert dest.read_bytes() == source
        else:
            dest.write_bytes(source)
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
        out = project / Path(*module.split(".")).with_suffix(".lean")
        out.parent.mkdir(parents=True, exist_ok=True)
        text = "\n".join(output)
        if not out.is_file() or out.read_text() != text:
            out.write_text(text)
        builds.append((group, module))
    partial_receipt = t / "fourier-direct-scalars-with-exact-integer-caps-preflight-dec05.json"
    partial_receipt.write_text(json.dumps({
        "kernel_verified": False,
        "inputs": {p.name: sha256(p.read_bytes()).hexdigest() for p in (scalar_file, tangent_file, quadratic_file, pilot_file, pilot_projection)},
        "seeds": verified,
    }, indent=2) + "\n")
    return builds, len(verified)


if __name__ == "__main__":
    modules_ready, available = stage()
    assert len(modules_ready) >= 2 and modules_ready[0][0] == "Group00" and modules_ready[1][0] == "Group01"
    for name, module in modules_ready[:2]:
        build(f"fourier-original-direct-scalars-and-integer-projection-{name.lower()}", project, [module], 6)
    while available < 97:
        sleep(25)
        modules_ready, available = stage()
    for name, module in modules_ready[2:]:
        try:
            build(f"fourier-original-direct-scalars-and-integer-projection-{name.lower()}", project, [module], 6)
        except RuntimeError as exc:
            print(exc, flush=True)
