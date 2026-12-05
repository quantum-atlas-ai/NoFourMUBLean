"""Factor each released Group00 mixed coefficient before applying the left inverse."""

from itertools import product
import json
import re

from continue_proofs_dec03 import t
from stage_remaining_group00_spectral_boxes import PILOT, quad, tangent
from stage_remaining_group00_ball_jets import install
from split_group00_integer_literals import split_literals
from stage_group00_core_frobenius_mass import array

SEED = 2346


def tangent_columns(seed=SEED):
    compact, data = quad.integer_frame(seed, tangent.read_atlas())
    released = (tangent.MUB6 / "FourierSeedEnclosures/Group00.lean").read_text()
    piece = released.split(f"def seed{seed} : Witness where\n", 1)[1].split("\n  radius :=", 1)[0]
    frame_den = tangent.read_numbers(piece.split("  frame := ⟨", 1)[1])[0]
    den = 36 * 2**80 * frame_den
    assert den % compact == 0
    return den, [[[num * (den//compact) for num in row] for row in col] for col in data]


def frozen_columns():
    base = (tangent.MUB6/"SeedAtlasFrozenBasisData.lean").read_text()
    frame = (tangent.MUB6/"SeedAtlasFrozenFrameData.lean").read_text()
    den = 36*int(re.search(r"^def denominator : ℤ := (\d+)$",base,re.M)[1])
    values = tangent.read_numbers(frame.split("def expanded : Fin 6 → Fin 6 → I → ℤ := ![",1)[1]
                                        .split("\ndef xnum",1)[0])
    assert len(values)==36*21
    return den, [[[values[21*(6*i+j)+k] for j in range(6)] for i in range(6)] for k in range(21)]


def compute(seed=SEED):
    du, tangent_grid = tangent_columns(seed)
    dx, normal_grid = frozen_columns()
    a,b = (quad.delta_columns(grid) for grid in (tangent_grid,normal_grid))
    coeff, error = quad.integer_weight(seed)
    mid = [[] for _ in range(30)]
    width = [[] for _ in range(30)]
    for u,v in product(a,b):
        for p in range(30):
            sign = -1 if p<15 else 1
            sample = (p+15)%30
            terms = [x*y for x,y in zip(u[p%15],v[p%15],strict=True)]
            mid[p].append(sign*sum(c*z for c,z in zip(coeff[sample],terms,strict=True)))
            width[p].append(sum(e*abs(z) for e,z in zip(error[sample],terms,strict=True)))
    inverse = json.loads(tangent.RECEIPT.read_bytes())["seeds"][str(seed)]["left_inverse_numerators"]
    closed_scale = quad.PROJECTION_SCALE * quad.WEIGHT_SCALE * du*dx
    prev = (PILOT/f"FrobeniusMixed{seed}.lean").read_text()
    scale = int(re.search(r"^def scale : ℤ := (\d+)$",prev,re.M)[1])
    _, m = array(prev,"midpoint")
    _, w = array(prev,"width")
    for i,row in enumerate(inverse):
        for j in range(84):
            assert sum(row[p]*mid[p][j] for p in range(30))*scale == m[i][j]*closed_scale
            assert sum(abs(row[p])*width[p][j] for p in range(30))*scale == w[i][j]*closed_scale
    packed = [[tangent_grid[d][i][k] for d in range(4)] for i in range(6) for k in range(6)]
    return packed,mid,width


def arrays(name, rows):
    assert rows and all(len(row)==len(rows[0]) for row in rows)
    entries = ",\n  ".join("#["+ ", ".join(map(str,row))+"]" for row in rows)
    return f"def {name} : Array (Array Int) := #[\n  {entries}]\n"


def stage(seed=SEED):
    tangent_grid, mid, width = compute(seed)
    data = """import Init.Data.Array.Lemmas

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.MixedChannelData2346

/-- Integer grid of the original corrected horizontal tangent. -/
""" + arrays("tangentData",tangent_grid) + """
/-- Exact center values in the thirty physical Gram channels, before projection. -/
""" + arrays("midpointData",mid) + """
/-- Exact outward radii in the thirty physical Gram channels. -/
""" + arrays("widthData",width) + """
/-- Read the numeric array with zero outside the finite axes. -/
def entry (data : Array (Array Int)) (i j : Nat) : Int :=
  ((data[i]?).getD #[])[j]?.getD 0

end MUB6Joint.PilotBox.MixedChannelData2346
"""
    install(PILOT/f"MixedChannelData{seed}.lean", split_literals(data.replace("2346",str(seed))))

    checked = """import MUB6Joint.PilotBox.MixedChannelData2346
import MUB6Joint.PilotBox.ProjectionChannels
import MUB6Joint.PilotBox.MixedCoefficient
import MUB6Joint.PilotBox.TangentArithmetic2346
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace MUB6Joint.PilotBox.MixedChannelCheck2346
open TangentArithmetic MixedChannelData2346
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis (expanded)

abbrev source := MUB6Joint.PilotBox.Seed2346.tables
abbrev tangentGrid := corrected Group00.seed2346.frame Group00FrameData.frame2346
abbrev product := MixedCoefficient.numerators tangentGrid expanded
abbrev channel := MixedCoefficient.quarter

/-- The literal grid is exactly the centered correction used by the real chart. -/
def packed : Grid 4 := fun i k j => entry tangentData (i.val*6+k.val) j.val

/-- The packed grid is the same corrected horizontal tangent used by the chart. -/
theorem grid_eq : tangentGrid = packed := by
  funext i k j
  revert j
  fin_cases i <;> fin_cases k <;> decide +kernel

private theorem product_eq : product = MixedCoefficient.numerators packed expanded := by
  change MixedCoefficient.numerators tangentGrid expanded = _
  rw [grid_eq]

/-- The integer midpoint lemma binds the physical center before projection. -/
theorem mid_eq (p : Fin 30) (j : Fin 84) :
    ProjectionChannels.rowMid source product channel p j = entry midpointData p.val j.val := by
  rw [product_eq]
  revert j
  fin_cases p <;> decide +kernel

/-- The integer outward radius agrees with the physical channel calculation. -/
theorem width_eq (p : Fin 30) (j : Fin 84) :
    ProjectionChannels.rowWidth source product channel p j = entry widthData p.val j.val := by
  rw [product_eq]
  revert j
  fin_cases p <;> decide +kernel

#print axioms mid_eq
#print axioms width_eq
run_cmd do
  for decl in [``mid_eq, ``width_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.MixedChannelCheck2346
"""
    install(PILOT/f"MixedChannelCheck{seed}.lean", checked.replace("2346",str(seed)))

    old = (PILOT/f"FrobeniusMixedBinding{seed}.lean").read_text()
    text = old.replace(f"FrobeniusMixedBinding{seed}", f"FactoredMixedBinding{seed}")
    text = text.replace(f"import MUB6Joint.PilotBox.FrobeniusMixed{seed}",
                        f"import MUB6Joint.PilotBox.FrobeniusMixed{seed}\nimport MUB6Joint.PilotBox.MixedChannelCheck{seed}")
    start = text.index("private theorem matches")
    stop = text.index("/-- The actual mixed",start)
    projection = """private theorem projected_check (i : Fin 21) (j : Fin 84) :
    (∑ p, inverse i p * MixedChannelData2346.entry MixedChannelData2346.midpointData p.val j.val) *
        FrobeniusMixed2346.scale =
      FrobeniusMixed2346.midpoint i j * ProjectedTensorBox.scale den ∧
    (∑ p, absInt (inverse i p) * MixedChannelData2346.entry MixedChannelData2346.widthData p.val j.val) *
        FrobeniusMixed2346.widthScale =
      FrobeniusMixed2346.width i j * ProjectedTensorBox.scale den := by
  revert j
  fin_cases i <;> decide +kernel

private theorem matches (i : Fin 21) (j : Fin 84) :
    ProjectedTensorBox.midpoint src inverse product quarter i j * FrobeniusMixed2346.scale =
      FrobeniusMixed2346.midpoint i j * ProjectedTensorBox.scale den ∧
    ProjectedTensorBox.width src inverse product quarter i j * FrobeniusMixed2346.widthScale =
      FrobeniusMixed2346.width i j * ProjectedTensorBox.scale den := by
  rw [ProjectionChannels.midpoint, ProjectionChannels.width]
  change (∑ p, inverse i p * ProjectionChannels.rowMid MixedChannelCheck2346.source
      MixedChannelCheck2346.product MixedChannelCheck2346.channel p j) * _ = _ ∧
    (∑ p, absInt (inverse i p) * ProjectionChannels.rowWidth MixedChannelCheck2346.source
      MixedChannelCheck2346.product MixedChannelCheck2346.channel p j) * _ = _
  simp only [MixedChannelCheck2346.mid_eq, MixedChannelCheck2346.width_eq]
  exact projected_check i j

"""
    install(PILOT/f"FactoredMixedBinding{seed}.lean", text[:start]+projection.replace("2346",str(seed))+text[stop:])
    print(f"{seed}: 2,520 channel entries and every projected midpoint and radius agree in exact integers.",flush=True)


if __name__ == "__main__":
    stage()
