"""Build the unchanged SC175 parameter and label checks separately from the operator."""

from pathlib import Path

from continue_proofs_dec03 import t

PREFIX = "NoFourMUBs.KernelAtlas.X.SC175"
HEADER = """import KernelAtlas.X.SC175.L2Data
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
"""

REPOS = [t / "sc175-upper-shared-geometry", t / "sc175-native-shared-geometry"]
RANGES = [(i,min(32,408-i)) for i in range(0,408,32)]


def replace_file(path, value):
    pending = path.with_suffix(".lean.writing-parameter-split")
    pending.write_text(value)
    pending.replace(path)


for root in REPOS:
    consumer = root / "SC175Consumer"
    shards = consumer / "CoverLabelChecks"
    shards.mkdir(exist_ok=True)
    for start, size in RANGES:
        out = HEADER + f"""
namespace {PREFIX}.CoverLabelChecks
open NoFourMUBs.KernelAtlas

/-- Check the original physical labels beginning at source index {start}. -/
theorem chunk{start:03d} : ∀ i : Fin {size},
    labEq (labT2 ({start}+i.val)) (labs2.getD ({start}+i.val) labZ) = true := by
  decide +kernel

#print axioms chunk{start:03d}
end {PREFIX}.CoverLabelChecks
"""
        replace_file(shards / f"Part{start:03d}.lean", out)

    imports = "".join(f"import SC175Consumer.CoverLabelChecks.Part{i:03d}\n" for i,_ in RANGES)
    intro = f"""
namespace {PREFIX}.CoverParams
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- The original SC175 tangent parameters on the release tables. -/
theorem t2parOK : T2ParOK cfg pq t2cfg tq2 := by decide +kernel

/-- The published norm parameter is nonnegative. -/
theorem nonnegative_bar : 0 ≤ pq.Kbar := by decide +kernel

private theorem checked_range {{start size b : ℕ}}
    (check : ∀ i : Fin size,
      labEq (labT2 (start+i.val)) (labs2.getD (start+i.val) labZ) = true)
    (lower : start ≤ b) (upper : b < start+size) :
    labEq (labT2 b) (labs2.getD b labZ) = true := by
  have hb : b-start < size := by omega
  simpa only [Nat.add_sub_of_le lower] using check ⟨b-start,hb⟩

/-- Every label in the release's indexed comparison tree equals the original label at that index. -/
theorem labTOK : labTreeOK labs2 labT2 408 = true := by
  simp only [labTreeOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range]
  refine ⟨by decide +kernel, ?_⟩
  intro b hb
"""
    branches = []
    for level, (i,size) in enumerate(RANGES[:-1]):
        command_indent = "  " + "  "*max(level-1,0)
        bullet_indent = "  " + "  "*level
        branches.append(command_indent + ("· " if level else "") + f"by_cases h{i:03d} : b < {i+size}")
        branches.append(bullet_indent +
                        f"· exact checked_range CoverLabelChecks.chunk{i:03d} (by omega) (by omega)")
    i,_ = RANGES[-1]
    branches.append("  " + "  "*(len(RANGES)-2) +
                    f"· exact checked_range CoverLabelChecks.chunk{i:03d} (by omega) (by omega)")
    rest = f"""
#print axioms labTOK
run_cmd do
  for n in [``t2parOK, ``nonnegative_bar, ``labTOK] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"

end {PREFIX}.CoverParams
"""
    replace_file(consumer / "CoverParams.lean", imports + HEADER + intro + "\n".join(branches) + "\n" + rest)
    p = consumer / "CoverReplay.lean"
    text = p.read_text()
    if "import SC175Consumer.CoverParams\n" not in text:
        a = "import SC175Consumer.PublishedOperator\n"
        assert text.count(a)==1
        text = text.replace(a,a+"import SC175Consumer.CoverParams\n")
        start = text.index("private theorem t2parOK")
        stop = text.index("/-- Recover continuous",start)
        text = text[:start] + "open CoverParams\n\n" + text[stop:]
        old = "(Rat.cast_nonneg.mpr (by decide +kernel))"
        assert text.count(old) == 1
        text = text.replace(old,"(Rat.cast_nonneg.mpr nonnegative_bar)")
        replace_file(p,text)
