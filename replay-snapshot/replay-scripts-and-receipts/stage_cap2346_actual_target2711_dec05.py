"""Generate the exact target chart binding for the released cap 2346:1."""
from hashlib import sha256
from pathlib import Path
import re

from continue_proofs_dec03 import build,t

project=t/'group00-geometry-qa'
current=t/'sc175-upper-four-source-joint-70cd56c9'
source_rel=Path('QatlibOpenQuestions/OpenQuestions/MUB6/FourierSeedEnclosures/Group08.lean')
authoritative=t.parent/'mub6-fourier-sc175-20261204'
published=(authoritative/source_rel).read_bytes()
target_source=project/source_rel
if target_source.exists():
    assert published==target_source.read_bytes()
else:
    target_source.write_bytes(published)

charts=current/'MUB6Joint/Mixed/ChartRows/Group08.lean'
text=charts.read_text()
frame=re.search(r'^private def frame2711 : .*$',text,re.M)[0]
assert len(re.findall(r'\(-?\d+/\d+\)',frame))==16
frame=frame.replace('private def frame2711','def frame2711')
assert 'entry := (2711, ⟨Group08.seed2711, Group08.seed2711_checked⟩)' in text
assert '  orient := 1' in text.split('def row2711 : SourceRow where',1)[1].split('private def',1)[0]
print('Read original target chart source',sha256(charts.read_bytes()).hexdigest(),flush=True)
lean="""import MUB6Joint.PilotBox.Cap2346Subdiv.TargetReadout
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group08
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open GramContinuation (Phase)
open CornerOutputMatrix (action real_matrix)
open Cap2346Output (backData backScale)

/-- The published target frame for seed 2711 in its original coordinates. -/
"""+frame+"""

private theorem back_rat :
    (Matrix.of fun i j => (backData i j : ℚ) / backScale) =
      Group08.seed2711.radius • frame2711 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem back_real :
    targetBack = (Group08.seed2711.radius : ℝ) • (Rat.castHom ℝ).mapMatrix frame2711 := by
  ext i j
  have r := congrFun (congrFun back_rat i) j
  change (backData i j : ℚ) / (backScale : ℚ) =
    Group08.seed2711.radius * frame2711 i j at r
  change (backData i j : ℝ) / (backScale : ℝ) =
    (Group08.seed2711.radius : ℝ) * (frame2711 i j : ℝ)
  exact_mod_cast r

private theorem rad_pos : (0 : ℝ) < Group08.seed2711.radius := by
  exact_mod_cast (show (0 : ℚ) < Group08.seed2711.radius by decide +kernel)

/-- Undo only the original radius normalization to obtain a target parameter. -/
noncomputable def parameter2711 (P : Phase) : EuclideanSpace ℝ (Fin 4) :=
  (Group08.seed2711.radius : ℝ) • (targetRead P + targetOffset Real.pi)

/-- The normalized unit-ball certificate yields strict interior at the actual target radius. -/
theorem parameter_inside (P : Phase)
    (inside : ∑ i, ((targetRead P + targetOffset Real.pi) i)^2 < 1) :
    ‖parameter2711 P‖ < (Group08.seed2711.radius : ℝ) := by
  have hn : ‖targetRead P + targetOffset Real.pi‖ < 1 := by
    apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    simpa only [EuclideanSpace.real_norm_sq_eq, one_pow] using inside
  rw [parameter2711, norm_smul, Real.norm_eq_abs, abs_of_pos rad_pos]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hn rad_pos

/-- The actual target coordinates recover the source corner plus the exact winding. -/
theorem parameter_readout (P : Phase) (i : Fin 4) :
    (targetCenter i : ℝ) +
      (action ((Rat.castHom ℝ).mapMatrix frame2711) (parameter2711 P)) i =
    cornerRead P i + 2*Real.pi*(capWinding i : ℝ) := by
  have h := target_readout P Real.pi i
  rw [back_real] at h
  have act :
      action ((Rat.castHom ℝ).mapMatrix frame2711) (parameter2711 P) =
        action ((Group08.seed2711.radius : ℝ) • (Rat.castHom ℝ).mapMatrix frame2711)
          (targetRead P + targetOffset Real.pi) := by
    change WithLp.toLp 2 (((Rat.castHom ℝ).mapMatrix frame2711) *ᵥ
      ((Group08.seed2711.radius : ℝ) • WithLp.ofLp (targetRead P + targetOffset Real.pi))) =
      WithLp.toLp 2 (((Group08.seed2711.radius : ℝ) • (Rat.castHom ℝ).mapMatrix frame2711) *ᵥ
        WithLp.ofLp (targetRead P + targetOffset Real.pi))
    rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
  rw [act]
  exact h

#print axioms parameter_inside
#print axioms parameter_readout
run_cmd do
  for thm in [``parameter_inside, ``parameter_readout] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346Subdiv
"""
dest=project/'MUB6Joint/PilotBox/Cap2346Subdiv/TargetChart2711.lean'
if not dest.exists() or dest.read_text()!=lean:
    dest.write_text(lean)
build('group00-2346-cap001-actual-2711-parameter-and-winding',project,
      ['MUB6Joint.PilotBox.Cap2346Subdiv.TargetChart2711'],6)
