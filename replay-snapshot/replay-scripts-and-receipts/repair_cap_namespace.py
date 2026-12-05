from pathlib import Path
import time
t=Path(__file__).resolve().parent
while not (t/'pilot-c1-and-caps.exit').exists():time.sleep(2)
f=t/'group00-geometry-qa/MUB6Joint/Mixed/Group00Caps.lean'
s=f.read_text()
if 'open QatlibOpenQuestions.MUB6.SeedAtlas\n' not in s:
    f.write_text(s.replace('open QatlibOpenQuestions.MUB6.SeedAtlas.Polar\n','open QatlibOpenQuestions.MUB6.SeedAtlas\nopen QatlibOpenQuestions.MUB6.SeedAtlas.Polar\n'))
