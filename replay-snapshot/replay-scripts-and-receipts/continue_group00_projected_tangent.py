"""Build the projected tangent consumer after its integer and norm inputs pass."""

import time

from continue_proofs_dec03 import build, done, t

required = ("group00-rational-tangent-error-lean", "group00-tangent-arithmetic-2346-kernel")
while not all(done(key) for key in required):
    time.sleep(30)
build("group00-project-actual-tangent", t / "group00-geometry-qa",
      ["MUB6Joint.PilotBox.TangentProjection"], 4)
