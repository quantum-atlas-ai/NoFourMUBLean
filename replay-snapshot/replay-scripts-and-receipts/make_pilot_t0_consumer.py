from pathlib import Path
import json
t=Path(__file__).resolve().parent
rows=[v for n in [2346,2569,2598,2634] for v in json.loads((t/f'group00-source-t0/PilotT0Seed{n}.json').read_bytes())['entries']]
seeds=[2346,2569,2598,2634]
pre="""import MUB6Joint.Mixed.Group00Coverage
import MUB6Joint.Mixed.Group00T0
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.Pilot
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar QatlibOpenQuestions.MUB6.AtlasAffineTransfer
"""
defs=[];decls=[]
for index,(a,k,g,b,wind) in enumerate(rows):
 if b not in seeds:continue
 assert not any(wind)
 i,j=seeds.index(a),seeds.index(b);cap=f'Generated.Seed{a}.caps {k}';row=f'Shard{a}to{a+1}.row{a}cap{k}'
 name=f'cap{a}to{b}';decls.append(name);s=f'(rows x c1 other (ids {i}))';d=f'(rows x c1 other (ids {j}))'
 defs.append(f"""
/-- Original cap {k} of seed {a} lands strictly inside the installed seed {b}. -/
theorem {name} (x : XExclusion (7/40)) (c1 : ∀ i, MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert) {{w : Fin 4 → ℝ}}
    (sphere : wnorm w = {s}.r)
    (hit : ({cap}).Hits {s}.r w) :
    SeedTargetEHolds (rows x c1 other) Mixed.noRecords E (ids {i})
      (.seed (.t0 (ids {j}) {row}.winding)) w := by
  change {d}.o = {s}.o ∧
    ∃ u, wnorm u < {d}.r ∧
      {d}.θ u = {s}.θ w + (2 * Real.pi) • fun k => ({row}.winding k : ℝ)
  simp only [rows_at_fourier] at sphere hit ⊢
  obtain ⟨u, interior, phase⟩ := AffineCaps.interiors {index} (w := w) sphere hit
  refine ⟨rfl, u, interior, ?_⟩
  funext k
  exact phase k
""")
assert len(defs)==2
out=pre+''.join(defs)+'\n'+'\n'.join('#print axioms '+x for x in decls)+'\nrun_cmd do\n  for decl in #['+', '.join(chr(96)*2+x for x in decls)+'] do\n    for ax in ← Lean.collectAxioms decl do\n      unless #['+', '.join(chr(96)*2+x for x in ['propext','Classical.choice','Quot.sound'])+'].contains ax do\n        throwError "{decl} uses {ax}"\nend MUB6Joint.MixedFourier.Pilot\n'
(t/'Group00Reciprocal.lean').write_text(out)
