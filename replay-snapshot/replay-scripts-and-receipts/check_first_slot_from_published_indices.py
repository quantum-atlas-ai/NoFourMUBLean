"""Check the four released source indices separately before assembling the first-ball slot."""
from continue_proofs_dec03 import build, t

tao = t / 'tao-current-lock-oq'
joint = tao / '.lake/mub6-joint/work/package'
build('first-original-slot-published-group00-indices-kernel', tao, [
    'QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00Indices',
], 4)
build('first-original-atlas-slot-current-lock', joint, ['MUB6Joint.Mixed.FirstAtlasSlot'], 4)
