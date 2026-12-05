"""Translate the validated first canonical left-inverse proposal into checkable integer matrices."""

import argparse
from fractions import Fraction
import gzip
import json
from pathlib import Path

from check_first_canonical_inverse_error import jacobian_boxes
from check_first_tangent_error import ROOT, mm
from export_atlas_frozen_basis import vector


def scaled(matrix, scale):
    values = [[x * scale for x in row] for row in matrix]
    if any(x.denominator != 1 for row in values for x in row):
        raise ValueError("target scale does not clear the source denominators")
    return [[int(x) for x in row] for row in values]


def lean_matrix(name, shape, rows):
    body = ",\n  ".join(vector(row) for row in rows)
    return f"def {name} : Matrix {shape} ℤ := Matrix.of ![\n  {body}]\n"


def export(basis):
    mid, rad = jacobian_boxes(basis)
    basis_data = json.loads(basis.read_text())
    denominator = max(
        Fraction.from_float(float.fromhex(q)).denominator
        for row in basis_data["T_hex"]
        for q in row
    )
    if denominator != 2**58:
        raise ValueError("unexpected frozen normal basis scale")
    packet = json.loads(
        gzip.decompress(
            (ROOT / "notes/seed0-canonical-left-proposal.json.gz").read_bytes()
        )
    )
    if packet["dyadic_denominator"] != 2**32:
        raise ValueError("unexpected source approximate inverse scale")
    xscale = 36 * denominator
    a = scaled(mid, 2**62 * xscale)
    r = scaled(rad, 2**49 * xscale)
    g = mm(list(zip(*a, strict=True)), a)
    return (
        """module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasForcedCompletionData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenFrameData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasNormalGramData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasRowPairs

/-!
# Integer verification tables for the canonical inverse of the first physical seed
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.InverseProposal

open Matrix NormalGram StoredJacobian NormalBasis
open ForcedCompletion.Seed0 (centerRe centerIm)

def aScale : ℤ := 2^62*xscale
def rScale : ℤ := 2^49*xscale
def wScale : ℤ := 2^32

def weightNum (i : K) (k : Fin 6) : ℤ :=
  let p := rows (rowIndex i)
  let a := centerRe p.1 k
  let b := centerIm p.1 k
  let c := centerRe p.2 k
  let d := centerIm p.2 k
  if isImag i then a*c+b*d else a*d-b*c

def radiusNum (i : K) (k : Fin 6) : ℤ :=
  let p := rows (rowIndex i)
  |centerRe p.1 k| + |centerIm p.1 k| + |centerRe p.2 k| + |centerIm p.2 k| + 2^14

def normalDiff (i : K) (k : Fin 6) (j : N) : ℤ :=
  let p := rows (rowIndex i)
  xnum (p.1,k) j-xnum (p.2,k) j

"""
        + lean_matrix("aNum", "K N", a)
        + lean_matrix("rNum", "K N", r)
        + lean_matrix("wNum", "N K", packet["left_proposal"])
        + lean_matrix("gNum", "N N", g)
        + """
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

def sourceCheck (i : K) (j : N) : Bool := decide
  (aNum i j=(∑ k, weightNum i k*normalDiff i k j) ∧
    rNum i j=(∑ k, radiusNum i k*|normalDiff i k j|))

def gramCheck (i j : N) : Bool := decide (gNum i j=(∑ k, aNum k i*aNum k j))

private theorem source_ok : ∀ i j, sourceCheck i j=true := by decide +kernel
private theorem gram_ok : ∀ i j, gramCheck i j=true := by decide +kernel

theorem numerator_bindings (i : K) (j : N) :
    aNum i j=(∑ k, weightNum i k*normalDiff i k j) ∧
    rNum i j=(∑ k, radiusNum i k*|normalDiff i k j|) :=
  of_decide_eq_true (source_ok i j)

theorem gram_binding (i j : N) : gNum i j=(∑ k, aNum k i*aNum k j) :=
  of_decide_eq_true (gram_ok i j)

theorem reference_box : ∀ i j, 256*|NormalGram.Seed0.referenceInt i j*aScale-aNum i j*4096| ≤
    4096*aScale := by decide +kernel

theorem radius_square : (∑ i, ∑ j, rNum i j^2)*(10^6)^2 ≤ 301^2*rScale^2 :=
  by decide +kernel

def residualNum (i : N) (k : K) : ℤ :=
  aNum k i*aScale*wScale-∑ j, gNum i j*wNum j k

theorem residual_square : (∑ i, ∑ k, residualNum i k^2)*(10^9)^2 ≤ 15^2*(aScale^2*wScale)^2 :=
  by decide +kernel

end QatlibOpenQuestions.MUB6.SeedAtlas.InverseProposal
"""
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("basis", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(export(args.basis))
