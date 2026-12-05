"""Consume the faster source-bound 2346 cubic proof in the original ball and atlas."""
from time import sleep

from assemble_actual_sc175_upper_join import put
from continue_proofs_dec03 import build
from replay_remaining_group00_continuations import FROM, TO, PILOT, local_closure
import verify_group00_2346_sliced_ball as sliced

variants = {
    sliced.analytic: 'SeparatedCubicBall2346',
    sliced.actual: 'SeparatedCubicActual2346',
    sliced.matched: 'SeparatedCubicMatched2346',
    'CubicBinding2346': 'FactoredExactCubic2346',
}

direct = 'group00-2346-real-cubic-predictor-interval-kernel'
cubic = 'group00-2346-factored-cubic-all-coefficients'
mixed = 'group00-2346-split-exact-mixed-physical-binding'

while not (sliced.ready(cubic) and sliced.ready(mixed)):
    if sliced.ready(direct):
        raise SystemExit(0)
    sleep(25)

for folder, name in ((FROM,sliced.analytic),(TO,sliced.actual),(TO,sliced.matched)):
    text=(folder/PILOT/(name+'.lean')).read_text()
    for old, new in variants.items():
        text = text.replace(old,new)
    put(folder/PILOT/(variants[name]+'.lean'),text.encode())

jets = sliced.prefix+variants[sliced.analytic]
atlas = sliced.prefix+variants[sliced.matched]
build('group00-2346-separated-coefficient-physical-closed-ball',FROM,[jets],6)
local_closure([jets])
assert jets in local_closure([atlas],match_existing=False)
build('group00-2346-separated-coefficient-original-atlas-field',TO,[atlas],6)
