"""Resume the 144-window Lean traversal once the first named window checks."""
from pathlib import Path
from time import sleep

from continue_proofs_dec03 import build
from emit_seed1_precision96_dec05 import dirname, options, prefix, project, source, window

session = Path(__file__).resolve().parent
base_namespace = "NoFourMUBs.KernelAtlas.Seed1Precision96"
opened = "open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed1Check"

def finished(job):
    log = session / f"{job}.log"
    gate = session / f"{job}.exit"
    return log.is_file() and gate.is_file() and gate.stat().st_mtime_ns >= log.stat().st_mtime_ns

def next_windows():
    for a,b in sorted(((a,b) for a in range(12) for b in range(12) if a or b),
                      key=lambda ij:(source / f"tangent-96-bits/slabs/Slab{ij[0]:02}_{ij[1]:02}.json").stat().st_size):
        module = window(a,b)
        try:
            build(f"seed1-96bit-{a:02}-{b:02}-assembled", project, [module])
        except RuntimeError as exc:
            print(exc,flush=True)

def assemble():
    import_helper = "\nimport Mathlib.Tactic.FinCases"
    base = f"{options}\nnamespace {base_namespace}\n{opened}\n"
    target = "subL cfg t2cfg (leafLH labs2 labT2 783)"
    for a in range(12):
        windows = [f"Window{a:02}{b:02}" for b in range(12)]
        imports = "\n".join(f"import {prefix}.{name}" for name in windows)
        branches = "\n".join(f"  · exact ⟨{name}.suffix00, {name}.checked⟩" for name in windows)
        (dirname/f"Row{a:02}.lean").write_text(f"""{imports}{import_helper}
{base}
theorem row{a:02} (b : Fin 12) :
    ∃ hs, {target} T1_{a} (L2.get b) L3 L4 L5 hs = true := by
  fin_cases b
{branches}

end {base_namespace}
""")
    imports = "\n".join(f"import {prefix}.Row{a:02}" for a in range(12))
    branches = "\n".join(f"  · exact row{a:02} b" for a in range(12))
    (dirname/"Whole.lean").write_text(f"""{imports}
import Lean.Util.CollectAxioms
{base}
private theorem indexed (a b : Fin 12) :
    ∃ hs, {target} (L1.get a) (L2.get b) L3 L4 L5 hs = true := by
  fin_cases a
{branches}

/-- Every phase window at the original seed has a checked 96-bit traversal. -/
theorem allWindows : ∀ c1 ∈ L1, ∀ c2 ∈ L2, ∃ hs, {target} c1 c2 L3 L4 L5 hs = true := by
  intro c1 h1 c2 h2
  obtain ⟨i, rfl⟩ := List.get_of_mem h1
  obtain ⟨j, rfl⟩ := List.get_of_mem h2
  exact indexed i j

#print axioms allWindows
run_cmd do
  for ax in ← Lean.collectAxioms ``allWindows do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

end {base_namespace}
""")
    build("seed1-96bit-all-144-windows", project, [f"{prefix}.Whole"])

def main():
    job = "seed1-96bit-00-00-assembled"
    while not finished(job):
        if any(finished(f"seed1-96bit-00-00-part{k:02}") and
               (session/f"seed1-96bit-00-00-part{k:02}.exit").read_text().strip() != "0" for k in range(12)):
            raise RuntimeError("pilot third-root checker needs repair")
        sleep(30)
    if (session/f"{job}.exit").read_text().strip() != "0":
        raise RuntimeError("pilot arithmetic assembly needs repair")
    next_windows()
    if all(finished(f"seed1-96bit-{a:02}-{b:02}-assembled") and
           (session/f"seed1-96bit-{a:02}-{b:02}-assembled.exit").read_text().strip() == "0"
           for a in range(12) for b in range(12)):
        assemble()

if __name__ == "__main__":
    main()
