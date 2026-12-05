"""Use the checked four base angles at every frequency and repair Lean's absolute-value tokenization."""
from continue_proofs_dec03 import t,strict,build,strict_charts
from pathlib import Path
p=strict/'.lake/mub6-joint/work/package';lib=p/'MUB6Joint';out=t/'strict-repaired-sources';out.mkdir(exist_ok=True)
def changes(s):
 old='  have h : ∀ i : Index, amplitude i = rounded angles (frequency i) := by decide +kernel'
 return s.replace('|*','| *').replace(old,'  have h : ∀ i : Index, amplitude i = rounded angles (frequency i) := by\n    simp only [rounded, product, base, initial_ok]\n    decide +kernel')
for relative in ['FourierTableChecks.lean',*[f'FourierPilot/Seed{i}Checks.lean' for i in (2346,2569,2598,2634,2728)]]:
 f=lib/relative;s=changes(f.read_text());f.write_text(s);g=out/relative;g.parent.mkdir(exist_ok=True);g.write_text(s)
g=out/'emit_fourier_source_pilot.py';g.write_text(changes((t/'snapshot/generators/emit_fourier_source_pilot.py').read_text()))
build('strict-table-rational-consumer-v2',p,['MUB6Joint.FourierTableChecks'])
strict_charts()
