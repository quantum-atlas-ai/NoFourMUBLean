"""Generate proof obligations, not presumed numeric answers, for every finite row."""
from pathlib import Path
W=Path('/home/timidly/.qatlas-lean-lib/tmp/pursue-mub6-581-local')
for k in range(6):
 lines=['import MUB6Research.MUB6DirectPair','','namespace QuantumAlgorithm.MUB6Phase.Exact','',
 'set_option maxRecDepth 65536','set_option maxHeartbeats 10000000','']
 for a in range(8*k,8*k+8):
  lines += [f'theorem checked_row_{a} : RowPass {a} := by decide +kernel','']
 lines += ['end QuantumAlgorithm.MUB6Phase.Exact','']
 with (W/f'DirectChecks{k}Probe.lean').open('x') as f:f.write('\n'.join(lines))
lines=[f'import DirectChecks{k}Probe' for k in range(6)]
lines+=['','namespace QuantumAlgorithm.MUB6Phase.Exact','',
 '/-- Every ordered representative a<=b, INCLUDING repeated labels, was actually checked. -/',
 'theorem all_rows (a : Fin 48) : RowPass a := by','  fin_cases a']
for a in range(48): lines += [f'  · exact checked_row_{a}']
lines += ['','end QuantumAlgorithm.MUB6Phase.Exact',
 '#print axioms QuantumAlgorithm.MUB6Phase.Exact.all_rows','']
with (W/'AllDirectChecksProbe.lean').open('x') as f:f.write('\n'.join(lines))
print('GENERATED_48_COMPLETE_ROW_OBLIGATIONS_IN_6_BATCHES')
