"""Propose and exactly verify rational positive-semidefinite witnesses for the Group00 Hessians."""

from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json
import sys


def rational_factor(a, bound, shift, scale):
    # Solve LDLᵀ of the rational complement. Round each signed square root
    # independently and validate the resulting Gram defect in exact arithmetic.
    size=len(a)
    gram=[[sum(x*y for x,y in zip(row,col)) for col in a] for row in a]
    d, lower=[], [[Q(i==j) for j in range(size)] for i in range(size)]
    target=bound-shift
    for i in range(size):
        diag=target**2-gram[i][i]-sum(lower[i][k]**2*d[k] for k in range(i))
        if diag<=0:
            return None
        d.append(diag)
        for j in range(i+1,size):
            lower[j][i]=(-gram[j][i]-sum(lower[j][k]*lower[i][k]*d[k] for k in range(i)))/diag
    witness=[]
    for i,row in enumerate(lower):
        out=[]
        for j,val in enumerate(row):
            q=val**2*d[j]
            floor=isqrt(q.numerator * scale**2 // q.denominator)
            out.append(floor if val>=0 else -floor)
        witness.append(out)
    entry=max(abs(gram[i][j] + sum((Q(x*y,scale**2) for x,y in zip(witness[i],witness[j])), Q(0))
                - int(i==j)*target**2) for i in range(size) for j in range(size))
    return target, witness, entry


def literal(x):
    x=Q(x)
    return f"({x.numerator}/{x.denominator})"


def matrix(rows):
    return "Matrix.of ![\n    " + ",\n    ".join("!["+", ".join(map(str,row))+"]" for row in rows)+"]"


def main():
    repo,workspace=map(Path,sys.argv[1:3])
    inputs=repo/'pursuits/mub6/notes/fourier-group00-quadratic-replay.json'
    result=json.loads(inputs.read_bytes())['seeds']
    den=2**32
    scale=2**40
    source="""import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Rat.Defs
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.QuadraticFrameData
open Matrix

/-- The integer certificate uses the common scale for the quadratic frame and its factor. -/
def scale : ℤ := 2^40

/-- The Gram defect of a scaled integer frame augmented by a second squared factor. -/
def defect (z : Matrix (Fin 21) (Fin 16) ℤ) (f : Matrix (Fin 21) (Fin 21) ℤ)
    (center : ℤ) (i j : Fin 21) : ℤ :=
  (∑ k : Fin 16, z i k*z j k) + (∑ k : Fin 21, f i k*f j k) -
    (if i = j then center^2 else 0)

"""
    labels=[]
    for seed,value in result.items():
        z=list(zip(*value['quadratic_numerators']))
        assert (len(z),len(z[0]))==(21,16)
        scaled=[[int(x*scale//den) for x in row] for row in z]
        assert all(x*scale%den==0 for row in z for x in row)
        a=[[Q(x,scale) for x in row] for row in scaled]
        cap=Q(value['normal_quadratic_norm_upper'])
        shift=Q(1,2**24)
        result=rational_factor(a,cap,shift,scale)
        assert result
        target,witness,entry=result
        epsilon=Q(1,2**28)
        assert entry<=epsilon and target**2+21*epsilon<=cap**2
        center_num=target*scale
        threshold=epsilon*scale**2
        assert center_num.denominator==threshold.denominator==1
        print(seed,'entry defect',float(entry),'remaining spectral slack',float(cap**2-target**2-21*epsilon))
        source+=f"""/-- Released seed {seed}, with the dyadic normal quadratic coefficients scaled to the common denominator. -/
def z{seed} : Matrix (Fin 21) (Fin 16) ℤ := {matrix(scaled)}

/-- Rational complement factor for the midpoint spectral bound of seed {seed}. -/
def factor{seed} : Matrix (Fin 21) (Fin 21) ℤ := {matrix(witness)}

/-- Exact entrywise Gram defect bound of the proposed quadratic chart. -/
theorem smallDefect{seed} : ∀ i j : Fin 21,
    Int.natAbs (defect z{seed} factor{seed} {int(center_num)} i j) ≤ {int(threshold)} := by
  decide +kernel

/-- The available spectral margin absorbs the entire Gram defect. -/
theorem upper{seed} : {literal(target)}^2 + (21 : ℚ)*{literal(epsilon)} ≤ {literal(cap)}^2 := by
  decide +kernel

"""
        labels.extend([f"``smallDefect{seed}",f"``upper{seed}"])
    source+="run_cmd do\n  for n in ["+", ".join(labels)+"""] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.QuadraticFrameData
"""
    out=workspace/'MUB6Joint/PilotBox/QuadraticFrameData.lean'
    out.write_text(source)
    print(out)


if __name__=='__main__':
    main()
