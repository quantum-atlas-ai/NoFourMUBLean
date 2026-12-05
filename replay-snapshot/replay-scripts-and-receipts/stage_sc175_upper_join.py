"""Prepare the exact SC175 certificate consumer for the checked ascending edge replay."""

from pathlib import Path
import hashlib
import json

from continue_proofs_dec03 import t, w


STAGE = '''import KernelAtlas.X.SC175.UpperPairs.Stage
import KernelAtlas.X.SC175.UpperPairs.Rows.All
import KernelAtlas.X.SC175.ColorCertificate.Released
import SC175Consumer.AllAtBars
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- The original admissible SC175 set has the full phase cover and physical graph obstruction. -/
noncomputable def stage_at_bars :
    StageCCert ((1 / (2 * Real.pi)) • Pmat tab.pq) (Tmat tcfg2 tq2)
      tq2.rHbar tq2.nbar pq.rbar pq.rFbar := by
  have ht : T2ParOK cfg pq t2cfg tq2 := by decide +kernel
  have hs : labsSmall labs2 = true := by decide +kernel
  have hK : 0 ≤ (pq.Kbar : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  exact stage_from_ordered CoverReplay.all_at_bars parOK ht tabOK labs2OK hs edges_checked
    ColorCertificate.noTwoReleased hK SourceOperator.source_op le_rfl le_rfl le_rfl le_rfl le_rfl

#print axioms stage_at_bars
run_cmd do
  for ax in ← Lean.collectAxioms ``stage_at_bars do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
'''


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_text() == text
    else:
        path.write_text(text)


if __name__ == '__main__':
    dest = t / 'sc175-upper-join-sources'
    area = Path('MUB6Joint/Mixed/FourPlacedExclusion.lean')
    original = (w / '.lake/mub6-joint/work/package' / area).read_text()
    source_import = 'import KernelAtlas.X.SC175.PilotSlabBars\nimport KernelAtlas.X.SC175.StageC2'
    certified_call = ('let C := stageC2 (Rat.cast_nonneg.mpr (by decide +kernel)) '
                      'PilotSlabs.source_op le_rfl le_rfl le_rfl le_rfl le_rfl')
    assert original.count(source_import) == original.count(certified_call) == 1
    candidate = original.replace(source_import, 'import SC175Consumer.StageUpper')
    candidate = candidate.replace(certified_call,
                                  'let C := NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.stage_at_bars')
    start = original.index('theorem four_exclude')
    finish = original.index(' :=\n  quartet_excluded', start)
    assert original[start:finish] in candidate
    files = {'SC175Consumer/StageUpper.lean': STAGE, str(area): candidate}
    for path, source in files.items():
        write(dest / path, source)
    digest = {file: hashlib.sha256(code.encode()).hexdigest() for file, code in files.items()}
    write(dest / 'source-digests.json', json.dumps(digest, indent=2) + '\n')
    print('Stage C consumer and the unchanged proposition of the four original seed exclusions.')
