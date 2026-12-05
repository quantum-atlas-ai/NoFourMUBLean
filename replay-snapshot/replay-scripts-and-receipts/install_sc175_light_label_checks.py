"""Check exactly the 408 source labels in the lightweight arithmetic project."""

from pathlib import Path
import re
import tomllib

from continue_proofs_dec03 import t

numbers=t/'sc175-light-qa'
name='KernelAtlas.SC175Replay.LabelChecks'
src=numbers/Path(*name.split('.')).with_suffix('.lean')
src.write_text("""import KernelAtlas.SC175Replay.Data
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ReplayLabels
open NoFourMUBs.KernelAtlas

private def key (a : Lab) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (a.w1, a.w2, a.w3, a.w4, a.w5, a.sn)

private def defaultLabel : Lab := ⟨0,0,0,0,0,0⟩

private theorem key_injective : Function.Injective key := by
  intro a b e
  cases a
  cases b
  simp only [key, Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
  rfl

private theorem key_at_index : ∀ b : Fin 408,
    key (labT2 b.val) = key (labs2.getD b.val defaultLabel) := by
  decide +kernel

/-- Every indexed physical label is a member of the original SC175 release list. -/
theorem all_labels (b : Nat) (hb : b < 408) : labT2 b ∈ labs2 := by
  have length : 408 ≤ labs2.length := by decide +kernel
  have hb' := lt_of_lt_of_le hb length
  have e := key_injective (key_at_index ⟨b,hb⟩)
  rw [e, List.getD_eq_getElem _ _ hb']
  exact List.getElem_mem hb'

#print axioms all_labels
run_cmd do
  for ax in ← Lean.collectAxioms ``all_labels do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.ReplayLabels
""")
for config in (numbers/'sc175-shared-core.toml', numbers/'sc175-shared.toml'):
    if not config.is_file():
        continue
    text=config.read_text()
    lib,=tomllib.loads(text)['lean_lib']
    if name in lib['roots']:
        assert name in lib['globs']
        continue
    marker='"KernelAtlas.SC175Replay.Data",'
    assert text.count(marker)==2
    text=text.replace(marker, marker+f' "{name}",')
    lib,=tomllib.loads(text)['lean_lib']
    assert name in lib['roots'] and name in lib['globs']
    config.write_text(text)

for root in (t/'sc175-upper-shared-geometry',t/'sc175-native-shared-geometry'):
    p=root/'SC175Consumer/CoverParams.lean'
    text=p.read_text()
    h='import KernelAtlas.X.SC175.L2Data\n'
    start=text.index('private theorem checked_range')
    end=text.index('run_cmd do',start)
    i=text.index(h)
    text='import KernelAtlas.SC175Replay.LabelChecks\n'+text[i:start]+text[end:]
    text=text.replace('``nonnegative_bar, ``labTOK','``nonnegative_bar')
    p.write_text(text)
    cover=root/'SC175Consumer/CoverReplay.lean'
    text=cover.read_text()
    assert text.count('(labTree_mem labTOK)')==1
    cover.write_text(text.replace('(labTree_mem labTOK)','ReplayLabels.all_labels'))
