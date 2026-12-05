from continue_proofs_dec03 import t,build
from pathlib import Path
paths=[t/'PhysicalAffineCap.lean',t/'group00-source-t0/MUB6Joint/Mixed/PhysicalAffineCap.lean',t/'group00-source-t0/MUB6Joint/Mixed/Group00T0.lean',t/'Group00Reciprocal.lean',t/'group00-geometry-qa/MUB6Joint/Mixed/Group00T0.lean',t/'group00-geometry-qa/MUB6Joint/Mixed/PhysicalAffineCap.lean']
for f in paths:
 s=f.read_text().replace('QatlibOpenQuestions.MUB6.AtlasAffineTransfer','QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer')
 a=s.find('  exact ⟨u, hu, fun i => by simpa only [show')
 if a>=0:
  b=s.index('\n\n#print',a)
  s=s[:a]+"""  have undo (j : Fin 4) : (a.sourceChart.radius : ℝ) * (w j / r) = w j := by
    change r * (w j / r) = w j
    field_simp
  exact ⟨u, hu, fun i => by simpa only [undo] using phase i⟩"""+s[b:]
 f.write_text(s)
build('pilot-physical-t0-v2',t/'group00-geometry-qa',['MUB6Joint.Mixed.Group00T0'])
