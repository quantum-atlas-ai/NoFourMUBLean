
## G25 extension: exact fibers and the swapped region

`MUB6CanonicalCylinderSymmetry` proves that the cylinder contains
(targetP,targetY,Z) for every Z whose real and imaginary components belong
to [-1,1]. This anchors the cell to the exact algebraic H/K pair, not merely
to its rational center. The supplied canonical pair obeys its exact MUB
constraints by G20; this assertion does not presume a feasible third matrix.

Swapping Y and Z preserves all full Hadamard-triple equations. The final
relative overlap is reversed, so its squared norm is transported via the
actual Hermitian inner-product conjugation theorem, not an informal symmetry.
The coordinate swap is involutive, and `swapBox` transports closed membership.
The Boolean witness selects the original or the swapped certificate;
`rejectEitherOrder_sound` proves both cases without weakening Feasible.

The swapped cylinder keeps all Y coordinates free and restricts Z instead.
`swapped_zero_fiber_outside` exhibits a point in the second region outside
the first. The regression verifies both correct and incorrect orientations,
both root failures, the exact free fibers, and the complete soundness theorem.
No claim is made that the union covers the original root. Other coordinate
permutations and phase transports still require separate precise proofs.
