"""Bind the original normal Hessian by checking each Gram channel once."""
from pathlib import Path
import json

from stage_cap2346_normal_mass_dec05 import build, emit, module, t, work
from stage_factored_mixed_2346 import arrays, frozen_columns
from stage_factored_quartic_2346 import channels
from stage_remaining_group00_spectral_boxes import quad, tangent
from split_group00_integer_literals import split_literals


def emit_checks(name, setup, predicate, rows):
    """Keep separate Lean modules for each outer row to bound reduction memory."""
    stubs = []
    for row in range(rows):
        filename = f"{name}{row:02}"
        body = "\n".join(
            f"private theorem block{b} : {predicate} {row} {b} = true := by decide +kernel"
            for b in range(21)
        )
        body += f"""
/-- All checked blocks in row {row} of the original coefficient table. -/
theorem {filename[0].lower() + filename[1:]} : ∀ b : Fin 21, {predicate} {row} b = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨{', '.join(f'block{b}' for b in range(21))}, True.intro⟩
"""
        emit(filename, [module + "." + setup], body)
        stubs.append(filename)
    return stubs


def cases(stubs, goal):
    proofs = ",\n    ".join(
        ", ".join(stub[0].lower() + stub[1:] + " b" for stub in stubs[k:k+4])
        for k in range(0, len(stubs), 4)
    )
    return f"""private theorem {goal} := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨{proofs}, True.intro⟩
"""


def stage():
    den, grid = frozen_columns()
    table, error = quad.integer_weight(2346)
    delta = quad.delta_columns(grid)
    mids, radii = channels(table, error, [delta, delta])
    assert len(mids) == len(radii) == 441
    inv = json.loads(tangent.RECEIPT.read_bytes())["seeds"]["2346"]["left_inverse_numerators"]
    stored = json.loads((t / "group00-projected-tensors-2346.json").read_bytes())["tensors"]["normal_derivative"]
    assert stored["midpoint_scale"] == quad.WEIGHT_SCALE * quad.PROJECTION_SCALE * den**2
    for j, (mid, rad) in enumerate(zip(mids, radii, strict=True)):
        assert [sum(a*b for a,b in zip(row, mid, strict=True)) for row in inv] == stored["midpoint_numerators"][j]
        assert [sum(abs(a)*b for a,b in zip(row, rad, strict=True)) for row in inv] == stored["box_width_numerators"][j]
    packed = [[grid[j][i][k] for j in range(21)] for i in range(6) for k in range(6)]
    # The channel arrays use the same orientation as the projected integer index.
    emit("ChannelData", [module + ".PhysicalData", "MUB6Joint.PilotBox.ProjectionChannels",
         "Mathlib.Tactic.FinCases"], split_literals(
        "open TangentArithmetic\n" +
        "open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis (expanded)\n" +
        "open MixedCoefficient (quarter)\n\n" +
        arrays("frozenData", packed).replace("def frozenData", "private def frozenData") +
        "\n/-- Unprojected integer midpoints, indexed by physical channel and product column. -/\n" +
        arrays("channelMids", list(zip(*mids, strict=True))) +
        "\n/-- Unprojected outward widths in the same order. -/\n" +
        arrays("channelWidths", list(zip(*radii, strict=True))) +
        """
/-- Read one exact coefficient from a serialized integer matrix. -/
def atEntry (A : Array (Array Int)) (i j : Nat) : Int :=
  ((A[i]?).getD #[])[j]?.getD 0

private def packedGrid : Grid 21 := fun i k j => atEntry frozenData (i.val * 6 + k.val) j.val

private theorem packed_eq : expanded = packedGrid := by
  funext i k j
  revert j
  fin_cases i <;> fin_cases k <;> decide +kernel

private def packedProducts := MixedCoefficient.numerators packedGrid packedGrid

/-- Exact intermediate channel values, using the original physical interval. -/
def ChannelMatches (p : Fin 30) (j : Fin 441) : Prop :=
  ProjectionChannels.rowMid centerTables packedProducts quarter p j = atEntry channelMids p.val j.val ∧
    ProjectionChannels.rowWidth centerTables packedProducts quarter p j = atEntry channelWidths p.val j.val

instance (p : Fin 30) (j : Fin 441) : Decidable (ChannelMatches p j) := by
  unfold ChannelMatches
  infer_instance

/-- The exact physical channel check supplies the corresponding original channel bounds. -/
theorem original_channels {p : Fin 30} {j : Fin 441} (h : ChannelMatches p j) :
    ProjectionChannels.rowMid centerTables gridProducts quarter p j = atEntry channelMids p.val j.val ∧
      ProjectionChannels.rowWidth centerTables gridProducts quarter p j = atEntry channelWidths p.val j.val := by
  simpa only [gridProducts, packed_eq] using h

/-- Check the original physical channels in one block of normal products. -/
def ChannelBlock (p : Fin 30) (b : Fin 21) : Bool :=
  (List.ofFn fun j : Fin 21 => j).all fun j => decide (ChannelMatches p (MixedTensor.order 21 21 (b,j)))

/-- The two physical channel tables reproduce the original midpoint and outward width. -/
def ProjectMatches (i : Fin 21) (j : Fin 441) : Prop :=
  (∑ p : Fin 30, inverse i p * atEntry channelMids p.val j.val) = midpoint i j ∧
    (∑ p : Fin 30, absInt (inverse i p) * atEntry channelWidths p.val j.val) = width i j

instance (i : Fin 21) (j : Fin 441) : Decidable (ProjectMatches i j) := by
  unfold ProjectMatches
  infer_instance

/-- Check the projection onto one output coordinate for a block of normal products. -/
def ProjectBlock (i b : Fin 21) : Bool :=
  (List.ofFn fun j : Fin 21 => j).all fun j => decide (ProjectMatches i (MixedTensor.order 21 21 (b,j)))
"""))
    physical = emit_checks("Channel", "ChannelData", "ChannelBlock", 30)
    projected = emit_checks("Projection", "ChannelData", "ProjectBlock", 21)
    all_rows = cases(physical, "channels (b : Fin 21) : ∀ p : Fin 30, ChannelBlock p b = true") + "\n"
    all_rows += cases(projected, "projection (b : Fin 21) : ∀ i : Fin 21, ProjectBlock i b = true")
    emit("EntryBinding", [f"{module}.{name}" for name in physical + projected] +
         ["Lean.Util.CollectAxioms"], "open MixedCoefficient (quarter)\n\n" + all_rows + """
/-- Exact midpoint and width binding of the physical normal Hessian at the published center. -/
theorem entry_checked (i : Fin 21) (j : Fin 441) : entryMatches i j := by
  obtain ⟨⟨b,k⟩,rfl⟩ := (MixedTensor.order 21 21).surjective j
  have pc (p : Fin 30) :
      ProjectionChannels.rowMid centerTables gridProducts quarter p (MixedTensor.order 21 21 (b,k)) =
        atEntry channelMids p.val (MixedTensor.order 21 21 (b,k)).val ∧
      ProjectionChannels.rowWidth centerTables gridProducts quarter p (MixedTensor.order 21 21 (b,k)) =
        atEntry channelWidths p.val (MixedTensor.order 21 21 (b,k)).val := by
    have h : ChannelMatches p (MixedTensor.order 21 21 (b,k)) :=
      of_decide_eq_true ((List.all_eq_true.mp (channels b p)) k (List.mem_ofFn.mpr ⟨k,rfl⟩))
    exact original_channels h
  have cert : ProjectMatches i (MixedTensor.order 21 21 (b,k)) :=
    of_decide_eq_true ((List.all_eq_true.mp (projection b i)) k (List.mem_ofFn.mpr ⟨k,rfl⟩))
  unfold entryMatches
  rw [ProjectionChannels.midpoint, ProjectionChannels.width]
  simpa only [fun p => (pc p).1, fun p => (pc p).2] using cert

#print axioms entry_checked
run_cmd do
  for ax in ← Lean.collectAxioms ``entry_checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
""")
    orig = work / Path(*module.split(".")) / "Physical.lean"
    source = orig.read_text()
    if f"import {module}.EntryBinding" not in source:
        body = "\n".join(line for line in source.splitlines() if f"import {module}.PhysicalRow" not in line)
        body = body[:body.index("private theorem all_entries")] + body[body.index("/-- The normalized target"):]
        body = body.replace("all_entries i j", "entry_checked i j")
        orig.write_text(f"import {module}.EntryBinding\n" + body + "\n")
    return physical, projected


if __name__ == "__main__":
    p, q = stage()
    print("All original midpoint and radius numerators rechecked over the integers.", flush=True)
    build("group00-2346-normal-hessian-factored-first", work, [f"{module}.{p[0]}", f"{module}.{q[0]}"], 6)
    build("group00-2346-normal-hessian-factored-all", work, [f"{module}.EntryBinding"], 6)
    build("group00-2346-normal-hessian-original-physical-center-factored", work, [f"{module}.Physical"], 6)
