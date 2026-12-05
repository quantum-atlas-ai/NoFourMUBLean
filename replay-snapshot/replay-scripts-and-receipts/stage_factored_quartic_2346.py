"""Reconstruct each Group00 quartic interval using three unprojected tensors."""

from itertools import product
import json
import math
import re

from continue_proofs_dec03 import t
from stage_factored_mixed_2346 import SEED, tangent_columns, frozen_columns, arrays
from stage_remaining_group00_spectral_boxes import PILOT, quad, tangent
from stage_remaining_group00_ball_jets import install
from split_group00_integer_literals import split_literals
from stage_group00_core_frobenius_mass import array


def channels(weights, errors, factors):
    order = len(factors)
    midpoint, width = [], []
    for columns in product(*factors):
        centers, radii = [], []
        terms = [[math.prod(cell) for cell in zip(*(col[i] for col in columns), strict=True)]
                 for i in range(15)]
        for p in range(30):
            if order % 2:
                sampled, sign = p, -1 if order == 3 else 1
            else:
                sampled, sign = (p + 15) % 30, -1 if p < 15 else 1
                if order == 4:
                    sign = -sign
            row = terms[p % 15]
            centers.append(sign * sum(c*x for c,x in zip(weights[sampled],row,strict=True)))
            radii.append(sum(e*abs(x) for e,x in zip(errors[sampled],row,strict=True)))
        midpoint.append(centers)
        width.append(radii)
    return midpoint, width


def quadratic_columns(seed, dx, normal):
    source = (tangent.JOINT / "PilotBox/QuadraticFrameData.lean").read_text()
    lint = source.split(f"def z{seed} : Matrix (Fin 21) (Fin 16) ℤ := Matrix.of ![",1)[1].split("\n/--",1)[0]
    vals = tangent.read_numbers(lint)
    assert len(vals) == 21*16
    assert re.search(r"^def scale : ℤ := 2\^40$",source,re.M)
    return dx * 2**40, quad.apply_normal(normal, [vals[j::16] for j in range(16)])


def compute(seed=SEED):
    du, u = tangent_columns(seed)
    dx, normal = frozen_columns()
    dq, q = quadratic_columns(seed, dx, normal)
    uq, q = quad.delta_columns(u), quad.delta_columns(q)
    w,e = quad.integer_weight(seed)
    t0,t1,t2 = (channels(w,e,fac) for fac in ([q,q],[uq,uq,q],[uq,uq,uq,uq]))
    common_projection = quad.PROJECTION_SCALE*quad.WEIGHT_SCALE
    scales = [common_projection*x for x in (dq**2,du**2*dq,du**4)]
    total = math.lcm(*scales)
    weights = [total//d for d in scales]
    mid,rad = ([[sum(a*b for a,b in zip(el,weights,strict=True)) for el in zip(*rows,strict=True)]
                for rows in zip(*quad.quartic_tensor(x,y,z),strict=True)]
              for x,y,z in zip(t0,t1,t2,strict=True))
    inverse = json.loads(tangent.RECEIPT.read_bytes())["seeds"][str(seed)]["left_inverse_numerators"]
    target = (PILOT/f"FrobeniusQuartic{seed}.lean").read_text()
    scale = int(re.search(r"^def scale : ℤ := (\d+)$",target,re.M)[1])
    for data, kind in zip((mid,rad),("midpoint","width"),strict=True):
        _, ref = array(target,kind)
        for i,row in enumerate(inverse):
            if kind == "width":
                row = list(map(abs,row))
            for j,col in enumerate(data):
                assert sum(a*b for a,b in zip(row,col,strict=True))*scale == ref[i][j]*total,(kind,i,j)
    return total,weights,list(map(list,zip(*mid,strict=True))),list(map(list,zip(*rad,strict=True)))


def stage(seed=SEED):
    common, factors, mid, rad = compute(seed)
    scale_q, scale_m, scale_u = factors
    data = """import Init.Data.Array.Lemmas

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.QuarticChannelData2346

/-- Integer numerators of the summed unprojected quartic midpoint channels. -/
""" + arrays("midpointData",mid) + """
/-- Integer numerators of the summed unprojected quartic channel radii. -/
""" + arrays("widthData",rad) + """
/-- Lookup of a channel and column in the exact projected-jet certificate. -/
def entry (data : Array (Array Int)) (i j : Nat) : Int :=
  ((data[i]?).getD #[])[j]?.getD 0

end MUB6Joint.PilotBox.QuarticChannelData2346
"""
    install(PILOT/f"QuarticChannelData{seed}.lean", split_literals(data.replace("2346",str(seed))))

    old = (PILOT/f"FrobeniusQuarticBinding{seed}.lean").read_text()
    text = old.replace(f"FrobeniusQuarticBinding{seed}",f"FactoredQuarticBinding{seed}")
    text = """import MUB6Joint.PilotBox.FactoredTensorEnclosures
import MUB6Joint.PilotBox.QuarticChannelData2346
import MUB6Joint.PilotBox.MixedChannelCheck2346
""".replace("2346",str(seed))+text
    lo = text.index("private abbrev dQ")
    hi = text.index("private theorem domain",lo)
    fs = ", ".join(map(str, [scale_q]*3+[scale_m]*6+[scale_u]))
    text = text[:lo] + f"private abbrev common : ℤ := {common}\nprivate def factors : Fin 10 → ℤ := ![{fs}]\n\n" +text[hi:]

    lo = text.index("private def entryMatch")
    hi = text.index("/-- The finite enclosure",lo)
    template = """open ProjectionChannels (rowMid rowWidth)
open QuarticChannelData2346 (entry midpointData widthData)

private theorem packed_terms :
    terms = QuarticPredictor.terms MixedChannelCheck2346.packed q du dq := by
  change QuarticPredictor.terms MixedChannelCheck2346.tangentGrid q du dq = _
  rw [MixedChannelCheck2346.grid_eq]

private def channelMatch (p : Fin 30) (j : Fin 256) : Prop :=
  (∑ t, rowMid src (terms t).products (terms t).sample p j * factors t) = entry midpointData p.val j.val ∧
  (∑ t, rowWidth src (terms t).products (terms t).sample p j * factors t) = entry widthData p.val j.val

private instance (p : Fin 30) (j : Fin 256) : Decidable (channelMatch p j) := by
  unfold channelMatch
  infer_instance

private theorem channels (p : Fin 30) (j : Fin 256) : channelMatch p j := by
  unfold channelMatch
  rw [packed_terms]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 16 16).surjective j
  revert b
  fin_cases p <;> fin_cases a <;> decide +kernel

private def projectedMatch (i : Fin 21) (j : Fin 256) : Prop :=
  (∑ p, inv i p * entry midpointData p.val j.val)*FrobeniusQuartic2346.scale =
    FrobeniusQuartic2346.midpoint i j * common ∧
  (∑ p, absInt (inv i p) * entry widthData p.val j.val)*FrobeniusQuartic2346.scale =
    FrobeniusQuartic2346.width i j * common

private instance (i : Fin 21) (j : Fin 256) : Decidable (projectedMatch i j) := by
  unfold projectedMatch
  infer_instance

private theorem projected_check (i : Fin 21) (j : Fin 256) : projectedMatch i j := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 8 32).surjective j
  revert b
  fin_cases i <;> fin_cases a <;> decide +kernel

private theorem matches (i : Fin 21) (j : Fin 256) :
    (∑ t, ProjectedTensorBox.midpoint src inv (terms t).products (terms t).sample i j * factors t) *
      FrobeniusQuartic2346.scale = FrobeniusQuartic2346.midpoint i j * common ∧
    (∑ t, ProjectedTensorBox.width src inv (terms t).products (terms t).sample i j * factors t) *
      FrobeniusQuartic2346.scale = FrobeniusQuartic2346.width i j * common := by
  rw [FactoredTensorEnclosures.sum_midpoint, FactoredTensorEnclosures.sum_width]
  have center_eq (p : Fin 30) := (channels p j).1
  have radius_eq (p : Fin 30) := (channels p j).2
  simp only [center_eq, radius_eq]
  exact projected_check i j

"""
    install(PILOT/f"FactoredQuarticBinding{seed}.lean", text[:lo]+template.replace("2346",str(seed))+text[hi:])
    print(f"{seed}: 7,680 unprojected channel entries reproduce the original quartic interval at all 5,376 projected entries.",flush=True)


if __name__ == "__main__":
    stage()
