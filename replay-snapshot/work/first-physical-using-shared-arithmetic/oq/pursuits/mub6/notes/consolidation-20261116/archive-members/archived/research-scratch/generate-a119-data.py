"""Propose finite Lean data from THIS run; the subsequent Lean checker supplies trust."""
from pathlib import Path
import hashlib, json
W=Path('/home/timidly/.qatlas-lean-lib/tmp/pursue-mub6-581-local')
F=W/'Sun2610-12180v1/replay-complete-20261010/full'
assert (W/'a119-complete-replay.exit').read_text().strip()=='0'
rows=[json.loads(s) for s in (F/'independent_pairs.jsonl').read_text().splitlines()]
assert [(r['a'],r['b']) for r in rows]==[(a,b) for a in range(48) for b in range(a+1,48)]
edges=[(r['a'],r['b']) for r in rows if r['possible_edge']]
adj={i:[] for i in range(48)}
for a,b in edges: adj[a].append(b); adj[b].append(a)
colors={}
for root in range(48):
 if root in colors: continue
 colors[root]=False; todo=[root]
 while todo:
  a=todo.pop()
  for b in adj[a]:
   if b in colors: assert colors[b]!=colors[a]
   else: colors[b]=not colors[a]; todo.append(b)
left=[a for a in range(48) if colors[a]]
lines=['import Mathlib.Data.Fin.Basic','import Mathlib.Data.List.FinRange','','/-! Exact pair enclosures from the completed arXiv:2610.12180v1 A119 replay.']
lines+=['Raw coordinates have denominator 2^44; no root semantics are asserted here.','Pair JSON SHA256: '+hashlib.sha256((F/'independent_pairs.jsonl').read_bytes()).hexdigest(),' -/','namespace QuantumAlgorithm.MUB6A119','']
lines+=['structure RawPair where','  a : Fin 48','  b : Fin 48','  realLo : ℤ','  realHi : ℤ','  imagLo : ℤ','  imagHi : ℤ','  deriving DecidableEq','','def edges : List (Fin 48 × Fin 48) := [']
lines+=['  '+', '.join(f'({a}, {b})' for a,b in edges[i:i+6])+(',' if i+6<len(edges) else ']') for i in range(0,len(edges),6)]
lines+=['','def leftSide : List (Fin 48) := ['+', '.join(map(str,left))+']','','set_option maxRecDepth 32768 in','def records : List RawPair := [']
for k,r in enumerate(rows):
 vals=[r['a'],r['b'],*r['real'],*r['imag']]
 lines.append('  ⟨'+', '.join(map(str,vals))+'⟩'+(',' if k+1<len(rows) else ']'))
lines+=['','end QuantumAlgorithm.MUB6A119','']
p=W/'A119DataProbe.lean'; generated='\n'.join(lines)
if p.exists(): assert p.read_text()==generated, 'generated data differs from actual file'
else: p.write_text(generated)
print('DATA_PROPOSAL',len(rows),'pairs',len(edges),'edges',len(left),'left labels','SOURCE_BYTES',p.stat().st_size)
