"""Prepare the global consumer to call the actual 97 affine exclusion theorems."""

import hashlib
import json
from pathlib import Path

from continue_proofs_dec03 import t


BASE = t / '97-direct-atlas-assembly'
DEST = t / '97-atlas-consumes-exclusions'


def write(path, text):
    if path.exists():
        assert path.read_text() == text
    else:
        path.write_text(text)


if __name__ == '__main__':
    text = (BASE / 'DirectCoverage.lean').read_text()
    start = text.index('/-- The complete original SC175 certificate')
    stop = text.index('private theorem origin', start)
    install = '''/-- Install the proved affine exclusion on the matched chart at its original atlas index. -/
private noncomputable def installed (i : Fin charts.length) (c1 : (charts.get i).Matched) : Mixed.SeedBallCert := by
  let j : Fin Whole.records.length := ⟨i.val, by simpa only [← same_entries, List.length_map] using i.isLt⟩
  have tab : (charts.get i).entry = Whole.records.get j := by
    simp [← same_entries, List.get_eq_getElem, j]
  let a := charts.get i
  let s := a.entry.2.val
  let method : Mixed.LocalMethod (center s) (dirs s) s.radius s.normal
      ((s.frame.t : ℝ) / s.frame.den) ((s.frame.lam : ℝ) / s.frame.den) := by
    dsimp only [s, a]
    rw [tab]
    exact Mixed.LocalMethod.ofAffine (Complete.all_exclude j)
  exact seedWithMethod _ a.entry.2.property method (fun k => (a.theta k : ℝ))
    ((Rat.castHom ℝ).mapMatrix a.frame) a.orient a.nonsingular c1

'''
    body = text[:start] + install + text[stop:]
    unused = 'open NoFourMUBs.StageC NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175\n'
    assert body.count(unused) == 1
    body = body.replace(unused, '')
    assert all(name not in body for name in ('stageC2', 'original_placement', '.transfer'))
    assert body.count('Complete.all_exclude j') == 1
    assert 'Mixed.greatest_from_seed (rows c1 other) E hs he (ids i) radius tao' in body
    files = {'DirectCoverage.lean': body, 'FourierChart.lean': (BASE / 'FourierChart.lean').read_text(),
             'Core.lean': (t / 'DirectAffineConsumer.lean').read_text()}
    DEST.mkdir(exist_ok=True)
    for name, payload in files.items():
        write(DEST / name, payload)
    receipt = {name: hashlib.sha256(payload.encode()).hexdigest() for name, payload in files.items()}
    write(DEST / 'source-digests.json', json.dumps(receipt, indent=2) + '\n')
    print('The candidate global consumer calls Complete.all_exclude at the matched original atlas index.')
