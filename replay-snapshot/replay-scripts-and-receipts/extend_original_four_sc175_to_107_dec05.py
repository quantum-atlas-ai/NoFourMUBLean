"""Use the verified original window (8,3) in the four actual affine enclosures."""
from hashlib import sha256
import json
from pathlib import Path

from continue_proofs_dec03 import build, t

geometry = t/'sc175-upper-shared-geometry'
consumer = t/'sc175-upper-four-source-joint-70cd56c9'
check = json.loads((t/'sc175-cell08-03-continuous-receipt.json').read_bytes())
root = Path('SC175Consumer/AuditedBars0803.lean')
assert sha256((geometry/root).read_bytes()).hexdigest() == check['source_sha256']
assert sha256((geometry/'.lake/build/lib/lean'/root.with_suffix('.olean')).read_bytes()).hexdigest() == check['olean_sha256']
assert check['axioms'] == ['Classical.choice','Quot.sound','propext']

path = geometry/'SC175Consumer/RecoveredBars107.lean'
contents = '''import SC175Consumer.RecoveredBars106
import SC175Consumer.AuditedBars0803
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.AuditCover.Extended107
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open ReplayWindows (Window)

/-- Append the newly audited original (8,3) root to the earlier checked windows. -/
noncomputable def recovered : List Window := AuditCover.recovered ++ At0803.recovered

/-- The enlarged cohort has 107 of the original published windows. -/
theorem count : recovered.length = 107 := rfl

/-- The new last window is the original (8,3) root. -/
theorem last_coordinates :
    let x := recovered.get ⟨106, by rw [count]; decide⟩
    (x.first.val, x.second.val) = (8,3) := rfl

/-- The continuous exclusion for all 107 audited windows uses the original radii. -/
theorem recovered_at_bars (i : Fin recovered.length) (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - (L1.get (recovered.get i).first).k / 192| ≤ 2^3 / 192)
    (h2 : |β m2 - (L2.get (recovered.get i).second).k / 192| ≤ 2^3 / 192)
    (cube : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β :=
  AuditCover.window_at_bars (recovered.get i) β h0 h1 h2 cube

#print axioms recovered_at_bars
run_cmd do
  for decl in #[``count, ``last_coordinates, ``recovered_at_bars] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.AuditCover.Extended107
'''
if not path.exists() or path.read_text() != contents:
    path.write_text(contents)

old = (consumer/'MUB6Joint/Mixed/FourPlacedRecovered.lean').read_text()
new = (old.replace('SC175Consumer.RecoveredBars106', 'SC175Consumer.RecoveredBars107')
       .replace('106 checked', '107 checked').replace('four_on_recovered', 'four_on_107')
       .replace('AuditCover.recovered', 'AuditCover.Extended107.recovered'))
path = consumer/'MUB6Joint/Mixed/FourPlaced107.lean'
if not path.exists() or path.read_text() != new:
    path.write_text(new)

if __name__ == '__main__':
    build('group00-four-enclosures-classified-on-107-original-windows', consumer,
          ['MUB6Joint.Mixed.FourPlaced107'], 8)
