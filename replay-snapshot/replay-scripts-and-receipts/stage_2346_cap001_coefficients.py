"""Bind interval coefficients to the original Group00 tables and target readout."""
from fractions import Fraction as Q
from pathlib import Path
import sys

run = Path(__file__).resolve().parent
out = run/'group00-geometry-qa/MUB6Joint/PilotBox/Cap2346Subdiv'
repo = run.parent/'mub6-fourier-sc175-20261204'
sys.path.insert(0, str(repo/'pursuits/mub6/experiments'))
from atlas_affine_transfers import read_atlas, read_seed, inverse

cert = run.parent/'mub6-intake-20261201/no-four/proof/seed_atlas/results/seed_atlas_certificate.json.gz'
atlas = read_atlas(cert)
source = atlas['seeds'][2346]
cap = source['caps']['caps'][1]
transfer = source['transfers'][cap['group_index']]
assert transfer['target']==2711 and transfer['kind']=='T1' and transfer['g']=='id'
target_center, target_frame, target_radius, target_sign = read_seed(atlas['seeds'][2711])
target_inv = inverse([[target_radius * a for a in row] for row in target_frame])

def lit(q):
    q = Q(q)
    return str(q.numerator) if q.denominator==1 else f'({q.numerator}/{q.denominator})'

def vec(v):
    return '!['+', '.join(map(lit,v))+']'

head = '''set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxQuadratic Matrix
open QatlibOpenQuestions.MUB6.FourierSeedReuse (piLow piHigh)
open QatlibOpenQuestions.MUB6.SeedAtlas
open scoped BigOperators
'''
tail = '\nend MUB6Joint.PilotBox.Cap2346Subdiv\n'
code = f'''import MUB6Joint.PilotBox.Cap2346Subdiv.Data
import MUB6Joint.PilotBox.Cap2346Output
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00

{head}

/-- Evaluate the original output inverse on an exact source phase direction. -/
def readRat (P : Fin 6 → Fin 6 → ℚ) (i : Fin 4) : ℚ :=
  ∑ s : Fin 6, ∑ k : Fin 6,
    ((Cap2346Output.phaseData i ⟨6*s.val+k.val, by omega⟩ : ℚ) /
      (Cap2346Output.phaseScale : ℚ)) * P s k

/-- The center of target seed 2711 in its archived parameter coordinates. -/
def targetCenter : Fin 4 → ℚ := {vec(target_center)}

/-- The recorded corner phase winding for cap 2346:1. -/
def capWinding : Fin 4 → ℤ := {vec(transfer['wind'])}

/-- Inverse of the recorded target frame including its radius. -/
def targetInverse : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of
  INVERSE_TABLE

/-- The output associated with the archived center and winding. -/
def offsetRat (pi : ℚ) (i : Fin 4) : ℚ :=
  ∑ j, targetInverse i j * (2 * pi * (capWinding j : ℚ) - targetCenter j)

/-- Constant term of the physical target predictor at a rational winding endpoint. -/
def originRat (pi : ℚ) (i : Fin 4) : ℚ :=
  readRat QatlibOpenQuestions.MUB6.FourierSeedReuse.Group00.seed2346.phases i + offsetRat pi i

/-- Membership of a rational coefficient in the interval consumed by the checker. -/
def fitsRat (b : Range) (q : ℚ) : Prop :=
  (b.lo : ℚ) ≤ (capFit.scale : ℚ) * q ∧ (capFit.scale : ℚ) * q ≤ (b.hi : ℚ)

/-- The two winding endpoints lie in the same certified constant interval. -/
theorem origin_fits : ∀ i, fitsRat (capFit.constant i) (originRat piLow i) ∧
    fitsRat (capFit.constant i) (originRat piHigh i) := by decide +kernel

/-- The stored inverse solves for target coordinates against the same target frame
used to define the exact thirty-six-phase readout. -/
theorem target_inverse :
    (Matrix.of fun i j => (Cap2346Output.backData i j : ℚ) / Cap2346Output.backScale) *
      targetInverse = 1 := by
  ext i j
  revert i j
  decide +kernel
'''
code = code.replace('INVERSE_TABLE','!['+',\n    '.join(map(vec,target_inv))+']')
(out/'Origin.lean').write_text(code+tail)

code = f'''import MUB6Joint.PilotBox.Cap2346Subdiv.Origin
import MUB6Joint.PilotBox.TangentControl2346

{head}
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open TangentArithmetic

/-- The exact tangent coefficients at the original source radius. -/
def linearRat (i j : Fin 4) : ℚ :=
  Group00.seed2346.radius * readRat (fun s k =>
    (corrected Group00.seed2346.frame Group00FrameData.frame2346 s k j : ℚ) /
      (correctedScale Group00.seed2346.frame : ℚ)) i

/-- All dyadic tangent coefficient boxes contain the released corrected tangent. -/
theorem linear_fits : ∀ i j, fitsRat (capFit.linear i j) (linearRat i j) := by
  intro i
  fin_cases i <;> decide +kernel
'''
(out/'Linear.lean').write_text(code+tail)
code = f'''import MUB6Joint.PilotBox.Cap2346Subdiv.Origin
import MUB6Joint.PilotBox.QuadraticPhysical2346

{head}
open QatlibOpenQuestions.MUB6.FourierSeedReuse (Group00)

/-- Read the already verified physical Hessian in the target coordinates. -/
def orderedRat (i j k : Fin 4) : ℚ :=
  readRat (fun a b => (QuadraticPhysical2346.grid a b (MixedTensor.order 4 4 (j,k)) : ℚ) /
    (QuadraticPhysical2346.den : ℚ)) i

/-- Exact coefficients on the original parameter sphere after merging ordered cross terms. -/
def secondRat (i : Fin 4) (j : Fin 10) : ℚ :=
  let (a,b) := monomial j
  Group00.seed2346.radius^2 *
    (if a = b then orderedRat i a a / 2 else (orderedRat i a b + orderedRat i b a) / 2)

/-- All dyadic Hessian coefficient boxes contain the physical Hessian readout. -/
theorem second_fits : ∀ i j, fitsRat (capFit.quadratic i j) (secondRat i j) := by
  intro i
  fin_cases i <;> decide +kernel
'''
(out/'Hessian.lean').write_text(code+tail)
