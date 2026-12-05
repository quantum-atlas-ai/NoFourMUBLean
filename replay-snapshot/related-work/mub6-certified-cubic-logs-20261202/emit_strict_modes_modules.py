"""Limit peak elaboration memory by closing one file after each group of verified convolution stages."""
from pathlib import Path
import sys
from emit_strict_modes_staged import emit

directory=Path(sys.argv[1]); source=emit()
name="QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentStages"
ns="QatlibOpenQuestions.MUB6.SeedAtlas.Laurent.Table"
i=source.index('def sTwoBlock');j=source.index('private theorem source_value')
prefix=source[:i].replace('private theorem append_value','theorem append_value')
parts=source[i:j].strip().split('\n\n')
groups=[];current=[];size=0
for part in parts:
    if current and size+len(part)>46000:
        groups.append(current);current=[];size=0
    # The final circuit theorem rewrites these stage evaluations recursively.
    lines=part.splitlines()
    for k,line in enumerate(lines):
        if line.startswith('private theorem ') and '_eval (χ : Character)' in line:
            lines[k]=line.replace('private theorem ','theorem ',1)
    current.append('\n'.join(lines));size+=len(part)
if current:groups.append(current)
out=directory/'SeedAtlasLaurentStages';out.mkdir(exist_ok=True)
options=source[source.index('/-! Coefficients'):source.index('private theorem append_value')]
for n,g in enumerate(groups):
    pre=prefix if n==0 else f'module\n\npublic import {name}.Part{n-1:02}\nimport Lean.Util.CollectAxioms\n\n'+options
    f=out/f'Part{n:02}.lean'
    f.write_text(pre+'\n\n'.join(g)+'\n\nend '+ns+'\n')
    print(f.stem,len(g),f.stat().st_size, g[-1].splitlines()[0][:38])
last='module\n\npublic import '+name+f'.Part{len(groups)-1:02}\nimport Lean.Util.CollectAxioms\n\n'+options+source[j:]
(directory/'SeedAtlasLaurentTable.lean').write_text(last)
