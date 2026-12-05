"""Route original affine exclusions through the existing audited mixed seed certificate."""
from pathlib import Path
import json

from continue_proofs_dec03 import build, strict, t
from stage_remaining_group00_ball_jets import install

current = t/'sc175-upper-four-source-joint'
frozen = strict/'.lake/mub6-joint/work/package'
mixed = Path('MUB6Joint/Mixed')
gate = 'group00-affine-certificate-uses-audited-local-exclusion-current-lock'


def prepare():
    transport = '''import MUB6Joint.Mixed.SourceRow
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- A quartet exclusion on every representative in the published affine phase envelope. -/
def SourceRow.AffineExclusion (a : SourceRow) : Prop :=
  let s := a.entry.2.val
  ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ), wnorm w ≤ (s.radius : ℝ) →
    frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ) →
    ¬ QuartetEdge (phaseMat Q)

/-- Keep the original chart and install its proved affine exclusion as its local method. -/
noncomputable def SourceRow.ofAffine (a : SourceRow) (affine : a.AffineExclusion)
    (c1 : a.Matched) : Mixed.SeedBallCert :=
  seedWithMethod a.entry.2.val a.entry.2.property (Mixed.LocalMethod.ofAffine affine)
    (fun j => (a.theta j : ℝ)) ((Rat.castHom ℝ).mapMatrix a.frame) a.orient a.nonsingular c1

/-- A matched Hadamard in the original parameter ball is excluded by its mixed seed certificate. -/
theorem SourceRow.affine_excludes (a : SourceRow) (affine : a.AffineExclusion)
    (c1 : a.Matched) {K : Mat6} (had : Hadamard6.IsHadamard K) (w : Fin 4 → ℝ)
    (within : wnorm w ≤ (a.entry.2.val.radius : ℝ))
    (matched : MatchedO a.orient
      (seedOf ((fun j => (a.theta j : ℝ)) + ((Rat.castHom ℝ).mapMatrix a.frame).mulVec w)) K) :
    ¬ QuartetEdge K :=
  (a.ofAffine affine c1).excludes ⟨had, w, within, matched⟩

#print axioms SourceRow.affine_excludes
run_cmd do
  for decl in [``SourceRow.ofAffine, ``SourceRow.affine_excludes] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier
'''
    for root in (current, frozen):
        install(root/mixed/'AffineCertificate.lean', transport)

    file = current/mixed/'Group00MatchedSC175.lean'
    text = file.read_text()
    if 'import MUB6Joint.Mixed.AffineCertificate\n' in text:
        return
    prior_source = text
    before = 'import MUB6Joint.Mixed.AffineMatched\n'
    assert text.count(before) == 1
    text = text.replace(before, 'import MUB6Joint.Mixed.AffineCertificate\n')
    start = text.index('/-- Install the original')
    end = text.index('/-- The exact SC175', start)
    text = text[:start] + '''private theorem affine_for (i : Fin 4) : (Pilot.chart i).AffineExclusion := by
  unfold SourceRow.AffineExclusion
  simpa only [Pilot.entry_at] using four_exclude i

/-- Install the original affine exclusion in the original matched chart as a mixed atlas row. -/
noncomputable def certified (i : Fin 4) (c1 : Pilot.MatchedChart i) : Mixed.SeedBallCert :=
  (Pilot.chart i).ofAffine (affine_for i) c1

''' + text[end:]
    old = '''    ¬ QuartetEdge K := by
  apply (Pilot.chart i).excludes_with_affine ?_ c1 had w within matched
  simpa only [Pilot.entry_at] using four_exclude i'''
    new = '''    ¬ QuartetEdge K :=
  (Pilot.chart i).affine_excludes (affine_for i) c1 had w within matched'''
    assert text.count(old) == 1
    updated = text.replace(old,new)
    sibling = frozen/mixed/file.name
    if sibling.exists():
        assert sibling.read_text() == prior_source
        sibling.write_text(updated)
    else:
        install(sibling,updated)
    file.write_text(updated)


def main():
    lock = json.loads((current/'lake-manifest.json').read_bytes())
    assert next(x['rev'] for x in lock['packages'] if x['name']=='Qatlib') == '93adf0b6c772cbd59b1197a7b3b9135548edb82f'
    prepare()
    build(gate,current,['MUB6Joint.Mixed.AffineCertificate'],6)


if __name__ == '__main__':
    main()
