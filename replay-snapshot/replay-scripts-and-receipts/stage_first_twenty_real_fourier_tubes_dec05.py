"""Check the common 97-entry real tube proof on the first twenty real entries before the full build."""
from pathlib import Path
import re
from time import sleep
from continue_proofs_dec03 import t,build
repo=t.parent/"mub6-fourier-sc175-20261204"
source=t/"mub6-current-97-after-original-roots/AffineTubeConsumer.lean"
original=source.read_text()
lines=original.splitlines()
lines=[line for line in lines if not re.match(r'^public import .*FourierTube.Group(0[5-9]|1\d|2[0-4])$',line)]
lean="\n".join(lines)+"\n"
rows=[x for x in lean.splitlines() if re.match(r'^  ⟨\(\d+,⟨FourierSeedReuse',x)]
assert len(rows)==97
first=rows[0]
alias="QatlibOpenQuestions.MUB6.FourierTube.Released"
lean=lean.replace(alias,"QatlibOpenQuestions.MUB6.FourierTube.FirstTwenty")
lean=lean.replace("public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Whole\n","")
start=lean.index(first)
end=lean.index("\n",lean.index(rows[-1]))
lean=lean[:start]+"\n".join(rows[:19]+[rows[19].removesuffix(",")+"]"])+lean[end:]
assert lean.count("⟨(2")==20
lean=lean.replace("All 97 Fourier affine records","The first twenty published Fourier affine records")
lean=lean.replace("actual stored error, with the released normal budget, is bounded uniformly on every original Fourier affine ball",
                  "actual stored error, with the released normal budget, is bounded uniformly on all twenty original Fourier affine balls")
lean=lean.replace("/-- The ordered source entries agree definitionally with the original complete release list. -/",
    "/-- The ordered source entries agree with the first five groups of the original release. -/")
lean=lean.replace("theorem same_entries : original.map Row.entry = Whole.records := rfl",
    "theorem same_entries : original.map Row.entry =\n"
    "    FourierSeedReuse.Group00.records ++ FourierSeedReuse.Group01.records ++\n"
    "      FourierSeedReuse.Group02.records ++ FourierSeedReuse.Group03.records ++\n"
    "      FourierSeedReuse.Group04.records := rfl")
top=repo/"QatlibOpenQuestions/OpenQuestions/MUB6/FourierTube/FirstTwenty.lean"
top.write_text(lean)
gate="published-fourier-fit-originals-01-04"
log,stop=(t/(gate+ext) for ext in (".log",".exit"))
while not (log.is_file() and stop.is_file() and stop.stat().st_mtime_ns>=log.stat().st_mtime_ns):
    sleep(25)
assert stop.read_text().strip()=="0"
build("published-first-twenty-fourier-real-whole-affine-balls",repo,
      ["QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.FirstTwenty"],4)
