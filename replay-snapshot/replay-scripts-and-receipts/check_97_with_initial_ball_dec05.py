"""Check the 97 Fourier replacements and original initial anchor in one atlas."""
import time

from assemble_actual_sc175_upper_join import JOINT
from continue_97_after_exact_roots_dec05 import finished
from continue_proofs_dec03 import build


while not finished('published-fourier-97-global-atlas-from-root-checks'):
    time.sleep(30)
build('published-fourier-97-with-original-initial-position', JOINT,
      ['MUB6Joint.Mixed.Coverage97WithFirst'],8)
