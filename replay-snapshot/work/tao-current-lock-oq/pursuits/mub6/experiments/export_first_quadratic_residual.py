"""Generate the source's 21×16 normal correction and all 480 integer quadratic residuals."""

import argparse
import gzip
import itertools
import json
from pathlib import Path

from check_first_hessian_error import center_frames
from check_first_tangent_error import ROOT
from export_atlas_frozen_basis import vector
from export_first_inverse_proposal import lean_matrix, scaled


def grid_table(name, matrix):
    rows = [
        vector([vector(row) for row in matrix[6 * i : 6 * i + 6]]) for i in range(6)
    ]
    return (
        f"def {name} : Fin 6 → Fin 6 → Fin 16 → ℤ := ![\n  "
        + ",\n  ".join(rows)
        + "]\n"
    )


def export(basis):
    _, u, h2, h = center_frames(basis)
    packet = json.loads(
        gzip.decompress(
            (ROOT / "notes/seed0-normal-tangent-proposals.json.gz").read_bytes()
        )
    )
    common = 36 * 2**58 * 2**32
    un = scaled(u, common)
    hn = scaled(h2, common)
    raw = [[(int(a * 2**31), int(b * 2**31)) for a, b in row] for row in h]
    residual = []
    for imag in (False, True):
        for i, l in itertools.combinations(range(6), 2):
            row = []
            for a, b in itertools.product(range(4), repeat=2):
                mid, rad = 0, 0
                for k in range(6):
                    ar, ai = raw[i][k]
                    br, bi = raw[l][k]
                    re, im = ar * br + ai * bi, ai * br - ar * bi
                    first = re if imag else -im
                    second = -im if imag else -re
                    radius = abs(ar) + abs(ai) + abs(br) + abs(bi) + 2**14
                    term = (un[6 * i + k][a] - un[6 * l + k][a]) * (
                        un[6 * i + k][b] - un[6 * l + k][b]
                    )
                    normal = hn[6 * i + k][4 * a + b] - hn[6 * l + k][4 * a + b]
                    mid += second * term + first * normal * common
                    rad += radius * (abs(term) + abs(normal) * common)
                row.append(abs(mid) + 2**13 * rad)
            residual.append(row)
    scalesq = (2**62 * common**2) ** 2
    if sum(a * a for row in residual for a in row) * 10**12 > 201**2 * scalesq:
        raise ValueError("invalid 480-entry second-order residual")
    return (
        """module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstTangentData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInverseProposalData

/-!
# All integer source bindings for the true first-seed second-order residual
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.QuadraticProposal

open Matrix StoredJacobian NormalBasis NormalGram FirstTangent InverseProposal
open ForcedCompletion.Seed0 (centerRe centerIm)

"""
        + lean_matrix("zNum", "N (Fin 16)", packet["normal_hessian"])
        + grid_table("hNum", hn)
        + lean_matrix("absNum", "K (Fin 16)", residual)
        + """
def leftParam (n : Fin 16) : Fin 4 := ⟨n.val/4, by omega⟩
def rightParam (n : Fin 16) : Fin 4 := ⟨n.val%4, Nat.mod_lt _ (by decide)⟩

def uDiff (i : K) (k : Fin 6) (j : Fin 4) : ℤ :=
  let p := rows (rowIndex i)
  uRaw p.1 k j - uRaw p.2 k j

def hDiff (i : K) (k : Fin 6) (j : Fin 16) : ℤ :=
  let p := rows (rowIndex i)
  hNum p.1 k j-hNum p.2 k j

def secondNum (i : K) (k : Fin 6) : ℤ :=
  let p := rows (rowIndex i)
  let a := centerRe p.1 k
  let b := centerIm p.1 k
  let c := centerRe p.2 k
  let d := centerIm p.2 k
  if isImag i then a*d-b*c else -(a*c+b*d)

def quadraticTerm (i : K) (k : Fin 6) (j : Fin 16) : ℤ := uDiff i k (leftParam j)*uDiff i k (rightParam j)

def hessianCheck (p : Cell) (j : Fin 16) : Bool :=
  decide (hNum p.1 p.2 j=(∑ k, xnum p k*zNum k j))

def residualCheck (i : K) (j : Fin 16) : Bool :=
  let mid := ∑ k, (secondNum i k*quadraticTerm i k j + weightNum i k*hDiff i k j*uDen)
  let rad := ∑ k, radiusNum i k*(|quadraticTerm i k j|+|hDiff i k j| * uDen)
  decide (absNum i j=|mid|+2^13*rad)

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem original_denominator : uDen=xscale*2^32 := by decide +kernel
theorem binds_hessian : ∀ p j, hessianCheck p j=true := by decide +kernel
theorem binds_residual : ∀ i j, residualCheck i j=true := by decide +kernel
theorem squared_residual : (∑ i, ∑ j, absNum i j^2)*(10^6)^2 ≤ 201^2*(2^62*uDen^2)^2 := by decide +kernel

end QatlibOpenQuestions.MUB6.SeedAtlas.QuadraticProposal
"""
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("basis", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(export(args.basis))
