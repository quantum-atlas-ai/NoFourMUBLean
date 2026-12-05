"""Use the checked Gram certificate on the original physical cap coordinates."""
from shutil import copy2
import time

from continue_proofs_dec03 import build, done, t

source = t.parent / 'mub6-fourier-sc175-20261204'
project = t / 'group00-geometry-qa'
module = 'QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCapBounds.lean'
key = 'original-cap-to-homogeneous-gram-input'

while not done(key):
    time.sleep(15)
copy2(source / module, project / module)
build('group00-2346-first-physical-cap-gram-consumer', project,
      ['MUB6Joint.PilotBox.FirstOriginalCorner2346'], 4)
