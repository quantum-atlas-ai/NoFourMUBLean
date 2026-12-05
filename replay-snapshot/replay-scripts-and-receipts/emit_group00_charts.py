"""Bind the four pilot enclosures to their original parameter maps and orientations."""
from pathlib import Path
import sys
from check_atlas_tangent_norms import read_atlas
from check_seed_atlas_cap_rows import decode_dyadic

def rat(token):
    q=decode_dyadic(token)
    return str(q.numerator) if q.denominator==1 else f"({q.numerator}/{q.denominator})"

def vec(values):
    return "!["+", ".join(values)+"]"

atlas=read_atlas()
rows=[]
for index in (2346,2569,2598,2634):
    data=atlas[index]
    assert data["o"] in (-1,1) and len(data["Mth"])==16 and len(data["theta0"])==4
    m=[rat(v) for v in data["Mth"]]
    matrix=vec([vec(m[start:start+4]) for start in range(0,16,4)])
    rows.append(f"⟨{index}, {vec([rat(v) for v in data['theta0']])},\n    {matrix}, {data['o']}⟩")
source="""import MUB6Joint.Mixed.FourierChart
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.Pilot
open NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2 Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Original source identifier, parameter phases, row-major parameter frame and orientation. -/
structure ChartCoords where
  seed : Fin 2775
  theta : Fin 4 → ℚ
  frame : Matrix (Fin 4) (Fin 4) ℚ
  orient : ℤˣ

/-- Exact dyadic source coordinates in the same order as the four rational enclosures. -/
def charts : Fin 4 → ChartCoords :=
  !["""+",\n    ".join(rows)+"""]

/-- Each parameter map belongs to the same published seed as its phase and tangent data. -/
theorem same_id (i : Fin 4) : (charts i).seed = (Group00.records.get i).1 := by
  fin_cases i <;> rfl

/-- All four real parameter frames have invertible determinants. -/
theorem nonsingular (i : Fin 4) : IsUnit (((Rat.castHom ℝ).mapMatrix (charts i).frame).det) := by
  have h : (charts i).frame.det ≠ 0 := by
    fin_cases i <;> rw [Matrix.det_succ_row_zero] <;>
      simp only [Fin.sum_univ_four, Matrix.det_fin_three] <;> decide +kernel
  rw [isUnit_iff_ne_zero, ← (Rat.castHom ℝ).map_det]
  exact_mod_cast h

/-- Original C1 field for this specific parameter map, orientation and affine enclosure. -/
def MatchedChart (i : Fin 4) : Prop :=
  let c := charts i
  let s := (Group00.records.get i).2.val
  let M := (Rat.castHom ℝ).mapMatrix c.frame
  let θ := fun j => (c.theta j : ℝ)
  ∀ w : Fin 4 → ℝ, wnorm w ≤ (s.radius : ℝ) →
    0 < seedR (seedOf (θ + M.mulVec w)) ∧
      ∃ Q : RMat6, ∃ N : Matrix I6 I6 ℤ, RepO c.orient (seedOf (θ + M.mulVec w)) (phaseMat Q) ∧
        frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ)

/-- A chart's genuine C1 proof and the shared Fourier exclusion fill every mixed seed field. -/
noncomputable def seed (i : Fin 4) (x : XExclusion (7/40)) (c1 : MatchedChart i) :
    Mixed.SeedBallCert :=
  checked_seed _ (Group00.records.get i).2.property x (fun j => ((charts i).theta j : ℝ))
    ((Rat.castHom ℝ).mapMatrix (charts i).frame) (charts i).orient (nonsingular i) c1

#print axioms nonsingular
#print axioms seed
run_cmd do
  for decl in #[``same_id, ``nonsingular, ``seed] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier.Pilot
"""
Path(sys.argv[1]).write_text(source)
