"""Bind the Frobenius jet bounds to the unchanged original Group00 balls."""

from fractions import Fraction
import json
import re

from continue_proofs_dec03 import t
from stage_remaining_group00_spectral_boxes import PILOT, quad
from replay_remaining_group00_continuations import PILOT as RELATIVE, TO
from stage_remaining_group00_ball_jets import install

SEEDS = (2346, 2569, 2598, 2634)
BINDINGS = {
    "CubicBinding": ("Cubic", "cubic_residual"),
    "QuarticBinding": ("Quartic", "quartic_residual"),
    "MixedBinding": ("Mixed", "mixed_derivative"),
    "JacobianBinding": ("QJac", "quadratic_derivative"),
}


def replace_one(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def ratio(q):
    value = Fraction(q)
    return f"{value.numerator}/{value.denominator}"


def bind_one(seed, stem, suffix, old, new):
    source = PILOT / f"{stem}{seed}.lean"
    text = source.read_text().replace(f"{stem}{seed}", f"Frobenius{stem}{seed}")
    projected = f"Projected{suffix}{seed}"
    target = f"Frobenius{suffix}{seed}"
    text = replace_one(text, f"SpectralFactor.scaled {projected}.scale {projected}.midpoint i j",
                      f"({target}.midpoint i j : ℝ) / ({target}.scale : ℝ)")
    text = text.replace(projected, target)
    if stem == "CubicBinding":
        text, n = re.subn(r"\(\(\d+ / \d+\) \+ \(\d+ / \d+\) : ℝ\)", f"({new} : ℝ)", text)
        assert n == 1
    else:
        assert old in text
        text = text.replace(old, new)
        if stem == "MixedBinding":
            text = replace_one(text, "  convert bound using 1\n  norm_num", "  exact bound")
        elif stem == "QuarticBinding":
            text = replace_one(text, "  rw [fourth_norm] at bound\n  convert bound using 1\n  norm_num",
                               "  simpa only [fourth_norm] using bound")
        else:
            text = replace_one(text, "  simp only [MixedTensor.dyad_norm] at bound\n  convert bound using 1\n  norm_num [pow_two,mul_assoc]",
                               "  simpa only [MixedTensor.dyad_norm, pow_two, mul_assoc] using bound")
    install(source.with_name(f"Frobenius{stem}{seed}.lean"), text)


def source_budgets():
    text = """import MUB6Joint.PilotBox.FrobeniusBudget
import MUB6Joint.PilotBox.QuadraticScalars

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.FrobeniusEnclosure
open QatlibOpenQuestions.MUB6.FourierSeedReuse
"""
    for seed in SEEDS:
        text += f"""
/-- Seed {seed} meets the scalar conditions at the exact released radius and phase budget. -/
theorem at{seed} :
    (QuadraticScalars.ofDirect FrobeniusBudget.seed{seed}).passes = true ∧
    (QuadraticScalars.ofDirect FrobeniusBudget.seed{seed}).r = Group00.seed{seed}.radius ∧
    (QuadraticScalars.ofDirect FrobeniusBudget.seed{seed}).budget = Group00.seed{seed}.normal :=
  ⟨QuadraticScalars.passes _ FrobeniusBudget.checked{seed}, rfl, rfl⟩

#print axioms at{seed}
"""
    decls = ", ".join(f"``at{k}" for k in SEEDS)
    text += f"""
run_cmd do
  for decl in [{decls}] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"

end MUB6Joint.PilotBox.FrobeniusEnclosure
"""
    install(PILOT/"FrobeniusEnclosure.lean", text)


def assemble_one(seed, original, alternative):
    old = {
        "cubic_residual": original["projected_jet_norm_upper"][2],
        "quartic_residual": original["projected_jet_norm_upper"][3],
        "mixed_derivative": original["mixed_and_normal_hessian_upper"][0],
        "quadratic_derivative": original["mixed_and_normal_hessian_upper"][2],
    }
    new = alternative["frobenius_bounds"]
    assert Fraction(alternative["all"]["positive_self_mapping_slack"]) > 0
    for stem, (suffix, label) in BINDINGS.items():
        bind_one(seed, stem, suffix, old[label], new[label])

    physical = (PILOT / f"PhysicalBall{seed}.lean").read_text()
    physical = physical.replace(f"PhysicalBall{seed}", f"FrobeniusPhysicalBall{seed}")
    physical = replace_one(physical, "import MUB6Joint.PilotBox.DirectRateBudget",
                           "import MUB6Joint.PilotBox.FrobeniusEnclosure")
    physical = physical.replace(f"DirectRateBudget.check{seed}", f"FrobeniusBudget.seed{seed}")
    physical = physical.replace("DirectRateBudget.update", "FrobeniusBudget.update")
    physical = replace_one(physical, "DirectRateBudget.rate,", "")
    for key in old:
        assert old[key] in physical
        physical = physical.replace(old[key], new[key])
    install(PILOT / f"FrobeniusPhysicalBall{seed}.lean", physical)

    jets = (PILOT / f"CertifiedBallJets{seed}.lean").read_text()
    for stem in [*BINDINGS, "PhysicalBall", "CertifiedBallJets"]:
        jets = jets.replace(f"{stem}{seed}", f"Frobenius{stem}{seed}")
    cubic = ratio(original["midpoint_spectral_bounds"]["cubic_residual"])
    error = ratio(Fraction(old["cubic_residual"]) - Fraction(cubic))
    jets = replace_one(jets, f"    convert mul_le_mul_of_nonneg_left (power_le_one d hd 3)\n      (by norm_num : (0:ℝ) ≤ {cubic} + {error}) using 1 <;> norm_num",
                       f"    exact mul_le_mul_of_nonneg_left (power_le_one d hd 3) (by norm_num : (0:ℝ) ≤ {new['cubic_residual']})")
    for key in old.keys() - {"cubic_residual"}:
        jets = replace_one(jets, old[key], new[key])
    install(PILOT / f"FrobeniusCertifiedBallJets{seed}.lean", jets)

    actual = (TO / RELATIVE / f"ActualDirect{seed}.lean").read_text()
    actual = actual.replace(f"ActualDirect{seed}", f"FrobeniusActualDirect{seed}")
    actual = replace_one(actual, "import MUB6Joint.PilotBox.DirectRateBudget",
                         "import MUB6Joint.PilotBox.FrobeniusEnclosure")
    actual = actual.replace(f"DirectRateBudget.check{seed}", f"FrobeniusBudget.seed{seed}")
    actual = actual.replace("DirectRateBudget.update", "FrobeniusBudget.update")
    actual = replace_one(actual, f"DirectRateBudget.seed{seed}", f"FrobeniusEnclosure.at{seed}")
    install(TO / RELATIVE / f"FrobeniusActualDirect{seed}.lean", actual)

    certified = (TO / RELATIVE / f"CertifiedActual{seed}.lean").read_text()
    for stem in ("ActualDirect", "CertifiedActual", "CertifiedBallJets", "PhysicalBall"):
        certified = certified.replace(f"{stem}{seed}", f"Frobenius{stem}{seed}")
    install(TO / RELATIVE / f"FrobeniusCertifiedActual{seed}.lean", certified)
    print(seed, "checked source edits", flush=True)


def stage_group():
    matched = (TO / RELATIVE / "CertifiedMatched2346.lean").read_text()
    for stem in ("CertifiedMatched", "CertifiedActual", "PhysicalBall"):
        matched = matched.replace(f"{stem}2346", f"Frobenius{stem}2346")
    matched = replace_one(matched, "DirectRateBudget.seed2346", "FrobeniusEnclosure.at2346")
    install(TO / RELATIVE / "FrobeniusCertifiedMatched2346.lean", matched)
    group = (TO / RELATIVE / "CertifiedGroup00.lean").read_text()
    group = group.replace("CertifiedGroup00", "FrobeniusCertifiedGroup00")
    group = group.replace("CertifiedMatched2346", "FrobeniusCertifiedMatched2346")
    for seed in SEEDS[1:]:
        for stem in ("CertifiedActual", "PhysicalBall"):
            group = group.replace(f"{stem}{seed}", f"Frobenius{stem}{seed}")
        group = replace_one(group, f"DirectRateBudget.seed{seed}", f"FrobeniusEnclosure.at{seed}")
    install(TO / RELATIVE / "FrobeniusCertifiedGroup00.lean", group)


if __name__ == "__main__":
    source_budgets()
    original = json.loads(quad.RECEIPT.read_bytes())["seeds"]
    alternative = json.loads((t / "group00-combined-frobenius-box-probe.json").read_bytes())
    for seed in SEEDS:
        assemble_one(seed, original[str(seed)], alternative[str(seed)])
    stage_group()
