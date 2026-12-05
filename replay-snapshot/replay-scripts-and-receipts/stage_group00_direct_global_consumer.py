"""Install the actual four SC175 rows in the global seed-atlas consumer."""
from pathlib import Path
import json
import time

from continue_proofs_dec03 import build, t
from stage_remaining_group00_ball_jets import install

current = t/'sc175-upper-four-source-joint'
mixed = current/'MUB6Joint/Mixed'
prefix = 'MUB6Joint.Mixed.'
local_gate = 'group00-four-original-closed-local-exclusions-current-lock'


def prepare():
    install(mixed/'Group00PublishedIndices.lean', '''import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.SourceTube
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Read each of the four original indices from its verified enclosure record. -/
def published_id (i : Fin 4) : Fin 2775 := (Group00.records.get i).1

/-- These are the literal original positions whose rows the atlas replaces. -/
theorem published_ids (i : Fin 4) :
    published_id i = (![2346, 2569, 2598, 2634] : Fin 4 → Fin 2775) i := by
  fin_cases i <;> rfl

/-- Every original index selects a unique certified Fourier enclosure. -/
theorem published_inj : Function.Injective published_id := by
  intro i j same
  have distinct : ∀ a b : Fin 4,
      (![2346, 2569, 2598, 2634] : Fin 4 → Fin 2775) a =
        (![2346, 2569, 2598, 2634] : Fin 4 → Fin 2775) b → a = b := by
    decide +kernel
  exact distinct i j (by simpa only [published_ids] using same)

#print axioms published_inj
run_cmd do
  for decl in [``published_ids, ``published_inj] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.SourceTube
''')

    install(mixed/'Group00DirectCoverage.lean', '''import MUB6Joint.Mixed.CheckedGroup00SC175
import MUB6Joint.Mixed.Group00PublishedIndices
import MUB6Joint.Mixed.FourierRows
import MUB6Joint.Mixed.SeedAnchor
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.SourceTube
open Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.Step2Topology NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibDev.OpenQuestions.MUB6
open QatlibOpenQuestions.MUB6.FourierSeedReuse (Witness)

/-- Replace each original Fourier slot with its checked SC175 exclusion clause. -/
noncomputable def direct_rows
    (other : (j : Fin 2775) → j ∉ Set.range published_id → SeedBallCert) :
    Fin 2775 → Mixed.SeedBallCert :=
  atlasRows published_id group00_excludes_row other

/-- At every original Group00 index, the global atlas reads the proved SC175 row. -/
theorem direct_at_fourier
    (other : (j : Fin 2775) → j ∉ Set.range published_id → SeedBallCert) (i : Fin 4) :
    direct_rows other (published_id i) = group00_excludes_row i :=
  atlasRows_hit published_id published_inj group00_excludes_row other i

/-- The original atlas keeps the Stage C row at each index outside Group00. -/
theorem direct_at_other
    (other : (j : Fin 2775) → j ∉ Set.range published_id → SeedBallCert)
    (j : Fin 2775) (not_fourier : j ∉ Set.range published_id) :
    direct_rows other j = Mixed.SeedBallCert.ofOriginal (other j not_fourier) :=
  atlasRows_miss published_id group00_excludes_row other j not_fourier

/-- The original Group00 chart has nonnegative radius at its published index. -/
private theorem seed_radius (i : Fin 4) : 0 ≤ (group00_excludes_row i).r := by
  let a := Pilot.chart i
  change 0 ≤ (a.entry.2.val.radius : ℝ)
  have checked := a.entry.2.property
  simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact_mod_cast checked.2.1

/-- The global coverage consumer uses the four original physical SC175 rows. -/
theorem greatest_with_sc175
    (other : (j : Fin 2775) → j ∉ Set.range published_id → SeedBallCert)
    (edge : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE (direct_rows other) Mixed.noRecords edge j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover (direct_rows other) Mixed.noRecords edge e))
    (tao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  have radius : 0 ≤ (direct_rows other (published_id 0)).r := by
    rw [direct_at_fourier]
    exact seed_radius 0
  exact Mixed.greatest_from_seed (direct_rows other) edge hs he (published_id 0) radius tao

#print axioms greatest_with_sc175
run_cmd do
  for decl in [``direct_at_fourier, ``direct_at_other, ``greatest_with_sc175] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.SourceTube
''')


def verified(key):
    log, status=(t/(key+suffix) for suffix in ('.log','.exit'))
    return (log.is_file() and status.is_file() and status.stat().st_mtime_ns>=log.stat().st_mtime_ns
            and status.read_text().strip()=='0')


def main():
    lock = json.loads((current/'lake-manifest.json').read_bytes())
    assert next(x['rev'] for x in lock['packages'] if x['name']=='Qatlib') == '93adf0b6c772cbd59b1197a7b3b9135548edb82f'
    prepare()
    build('group00-direct-global-original-indices-kernel', current, [prefix+'Group00PublishedIndices'], 4)
    while not verified(local_gate):
        time.sleep(30)
    build('global-consumes-four-original-closed-sc175-rows-current-lock', current, [prefix+'Group00DirectCoverage'], 8)


if __name__ == '__main__':
    main()
