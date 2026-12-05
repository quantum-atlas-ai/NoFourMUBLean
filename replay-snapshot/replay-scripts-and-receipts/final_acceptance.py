"""Produce the closed acceptance probe for the final declaration on actual complex orthonormal bases."""
import argparse
import re
from pathlib import Path

def identifier(name):
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*",name):
        raise ValueError("expected a qualified Lean name")
    return name

def render(module,decl):
    return f"""import {identifier(module)}
import QatlibOpenQuestions.OpenQuestions.MUB6.CompleteAtlasMaximum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Acceptance
open QatlibDev.OpenQuestions.MUB6

theorem exact_maximum : IsGreatest {{k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b}} 3 :=
  {identifier(decl)}

theorem at_most_three {{k : ℕ}} (b : Fin k → Basis6) (h : BasisMUBFamily b) : k ≤ 3 :=
  exact_maximum.2 ⟨b, h⟩

#print axioms exact_maximum
#print axioms at_most_three
run_cmd do
  for decl in #[``exact_maximum, ``at_most_three] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{{decl}} uses {{ax}}"
end MUB6Acceptance
"""

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('module');p.add_argument('declaration');p.add_argument('probe',type=Path)
    a=p.parse_args();a.probe.write_text(render(a.module,a.declaration))
