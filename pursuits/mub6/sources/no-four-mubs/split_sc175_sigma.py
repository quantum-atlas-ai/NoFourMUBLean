"""Separate the SC175 operator test and its 36 original diagonal-dominance checks."""

import hashlib
from pathlib import Path


NAMESPACE = "NoFourMUBs.KernelAtlas.X.SC175"
MODULE = "KernelAtlas.X.SC175"
SOURCE_HASH = "d1b634996390a69073f1faaf51d946dcb6eff10e19f2c15976c7fb33a3a5a962"
OPTIONS = "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"


def module(imports, body):
    return "".join(f"import {name}\n" for name in imports) + "\n" + OPTIONS + (
        f"namespace {NAMESPACE}\nopen Hadamard6 NoFourMUBs.KernelAtlas\n\n{body}\nend {NAMESPACE}\n"
    )


def proofs(root: Path) -> dict[str, str]:
    """Render the original declarations and check each finite source pair at a concrete index."""
    original = (root / "Sigma.lean").read_text()
    if hashlib.sha256(original.encode()).hexdigest() != SOURCE_HASH:
        raise ValueError("SC175 Sigma does not match the pinned source")
    pre, fields = original.split("theorem sigmaOK_ :", 1)
    _, rest = fields.split("theorem e0OK_ :", 1)
    e0, j1 = rest.split("theorem j1OK_ :", 1)
    j1 = j1.split(f"end {NAMESPACE}", 1)[0].strip()
    data = pre.rstrip() + f"\n\nend {NAMESPACE}\n"
    group = [MODULE + ".SigmaData"]
    output = {"SigmaData": data, "SigmaOperator": module(group,
        "theorem e0OK_ :" + e0.rstrip() + "\n\n" +
        "/-- The released 64-bit complex grid passes every original Taylor and remainder check. -/\n" +
        "theorem sigmaGrid : epB tabN = true := by\n" +
        "  have h := e0OK_\n  simp only [e0OK, Bool.and_eq_true] at h\n  exact h.1.1\n")}
    row_check = """noncomputable def sigmaCell (p q : I6) : Bool :=
  decide (offRow tabN (frameOf tcfg2 tq2) sigq p q ≤ remQ tabN (frameOf tcfg2 tq2) sigq p q p q) &&
  decide (offCol tabN (frameOf tcfg2 tq2) sigq p q ≤ remQ tabN (frameOf tcfg2 tq2) sigq p q p q)
"""
    output["SigmaCell"] = module(group, "/-- Both released Gershgorin bounds at one matrix coordinate. -/\n" + row_check)
    adj = []
    names = []
    index = lambda i: f"(.{'inl' if i < 3 else 'inr'} {i % 3})"
    for p in range(6):
        for q in range(6):
            short = f"SigmaRows.Row{p}{q}"
            name = f"sigmaRow{p}{q}"
            names.append(name)
            adj.append(MODULE + "." + short)
            output[short] = module([MODULE + ".SigmaCell"],
                f"/-- Published row and column bound at the flattened coordinate ({p},{q}). -/\n"
                f"theorem {name} : sigmaCell {index(p)} {index(q)} = true := by decide +kernel\n")
    check = """theorem sigmaOK_ : sigmaOK tabN (frameOf tcfg2 tq2) sigq sigmaq = true := by
  unfold sigmaOK
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨sigmaGrid, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩, ?_⟩
  change allI6 (fun p => allI6 (sigmaCell p)) = true
  simp only [allI6, """ + ", ".join(names) + """, Bool.and_self]

"""
    output["Sigma"] = module([MODULE + ".SigmaOperator", *adj], check + "theorem j1OK_ :" + j1 + "\n")
    return output


def split(root: Path) -> None:
    """Write the split sources into a new materialized release."""
    output = proofs(root)
    for short, content in output.items():
        path = root / Path(*short.split(".")).with_suffix(".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        if short != "Sigma" and path.exists() and path.read_text() != content:
            raise FileExistsError(path)
        path.write_text(content)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="the original SC175 directory from the pinned release")
    parser.add_argument("destination", type=Path, help="a new directory for the generated modules")
    args = parser.parse_args()
    generated = proofs(args.source)
    args.destination.mkdir()
    for short, body in generated.items():
        path = args.destination / Path(*short.split(".")).with_suffix(".lean")
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_text(body)
