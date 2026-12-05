"""Certify each interval row in a separate kernel reduction before summing."""

from fractions import Fraction
import json
import re

from continue_proofs_dec03 import t
from stage_remaining_group00_spectral_boxes import PILOT, NAMES
from stage_group00_core_frobenius_mass import array, emit_operator


def stage(seed, label, cap):
    suffix = NAMES[label] + str(seed)
    # The input is identical to the already staged direct matrix enclosure.
    from_previous = (PILOT / f"Frobenius{suffix}.lean").read_text()
    _, mids = array(from_previous, "midpoint")
    _, widths = array(from_previous, "width")
    scales = re.findall(r"^def (?:scale|widthScale) : ℤ := (\d+)$", from_previous, re.M)
    assert len(scales) == 2 and scales[0] == scales[1]
    scale = int(scales[0])
    columns = len(mids[0])
    assert len(mids) == len(widths) == 21
    assert all(len(row) == columns for row in mids + widths)
    bounds = [sum((abs(m)+r)**2 for m,r in zip(mid,rad,strict=True))
              for mid,rad in zip(mids,widths,strict=True)]
    assert Fraction(sum(bounds), scale**2) <= cap**2

    name = "FrobeniusRows" + suffix
    banks = {}
    for field, rows in (("midpoint", mids), ("width", widths)):
        definitions = []
        refs = []
        for i, row in enumerate(rows):
            ref = f"{field}{i:02d}"
            refs.append(ref)
            encoded = ", ".join(map(str,row))
            definitions.append(f"private def {ref} : Array Int := #[{encoded}]\n")
        definitions.append(f"def {field}Data : Array (Array Int) := #[{', '.join(refs)}]\n")
        banks[field] = "\n".join(definitions)

    proofs=[]
    for i, bound in enumerate(bounds):
        proofs.append(f"""
private theorem row{i:02d} : rowMass {i} = {bound} := by
  change rowWeights midpoint{i:02d} width{i:02d} = _
  decide +kernel
""")
    indices = range(len(bounds))
    rewrite = ", ".join(f"row{i:02d}" for i in indices)

    lean = f"""import Init.Data.Fin.Lemmas
import Init.Data.List.OfFn
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.{name}

def columns : Nat := {columns}
def scale : Int := {scale}

{banks['midpoint']}
{banks['width']}

/-- Read one entry of the unchanged projected interval arrays. -/
def entry (data : Array (Array Int)) (i j : Nat) : Int :=
  ((data[i]?).getD #[])[j]?.getD 0

/-- Sum the squares of the upper endpoints for two rows of integer numerators. -/
def rowWeights (m w : Array Int) : Int :=
  (List.ofFn fun j : Fin columns =>
    ((Int.ofNat (m[j.val]?.getD 0).natAbs) + w[j.val]?.getD 0)^2).sum

/-- The exact squared upper endpoints in one row. -/
def rowMass (i : Nat) : Int :=
  rowWeights (midpointData[i]?.getD #[]) (widthData[i]?.getD #[])

/-- Integer norm numerator before dividing by the common scale. -/
def mass : Int := (List.ofFn fun i : Fin 21 => rowMass i).sum
{''.join(proofs)}
private theorem mass_eq : mass = {sum(bounds)} := by
  simp only [mass, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil,
    Fin.val_succ, Fin.val_zero, Nat.reduceAdd]
  rw [{rewrite}] <;> decide +kernel

/-- Compare the integer norm numerator with the chosen rational cap. -/
theorem checked : mass * ({cap.denominator} : Int)^2 ≤ (scale*{cap.numerator})^2 := by
  rw [mass_eq] <;> decide +kernel

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

end MUB6Joint.PilotBox.{name}
"""
    path = PILOT / (name+".lean")
    if path.is_file():
        assert path.read_text()==lean
    else:
        path.write_text(lean)
    return name


if __name__ == "__main__":
    caps = json.loads((t/"group00-combined-frobenius-box-probe.json").read_bytes())["2346"]["frobenius_bounds"]
    for label, cap in caps.items():
        q = Fraction(cap)
        numeric = stage(2346,label,q)
        operator = emit_operator(2346,label,q,numeric,prefix="FrobeniusRowOperator",
                                 unfold=("rowMass","rowWeights","entry"))
        print(numeric, operator, flush=True)
