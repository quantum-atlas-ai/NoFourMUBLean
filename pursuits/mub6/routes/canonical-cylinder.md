# G25: certified canonical cylinders in the 132-real search domain

## Frozen scope and ownership

The parent endpoint is unchanged: exclude arbitrary four complex MUBs in C^6.
This route produces an actual accepted local rational box, not the full root.
It depends only on the committed G18/G19 reconstruction and G23 paper theorem.
Source-bound numerical certificate: McNultyWeigert2012.Quantitative in Papers.
All new domain/cell machinery belongs to QuantumAlgorithm/OpenQuestions/MUB6, not Foundations.

## Reconstruction and error transport

Let P and Y be the retained 4x4 and 5x5 complex blocks. The first matrix is
extendDephasedFirst(fillFirstRows(fillFirstColumns(P))); the next is
extendDephasedOther(fillOtherRows(Y)). Their exact canonical restrictions
are targetP[i,j]=H[i+1,j+1] and targetY[i,j]=K[i+1,j].
The first map has entrywise complex error at most 16 epsilon: the corner
contains the sum of all 16 retained entries. The other map costs 5 epsilon.
The exact canonical restrictions reconstruct H,K by their proved Gram sums.

Choose epsilon=3/10^15. Then 16 epsilon < delta=1/20180737924704.
Any complete feasible triple whose P,Y lie within this tolerance is impossible:
its actual third Hadamard's first column is unit-modulus, starts at one, and
has squared overlap 6 with every column of the first two. This directly
contradicts G23.no_flat_extension_within_radius. Z is not narrowed.

## Executable rational leaf

Use s=866025403784438647/10^18 as the center for sqrt(3)/2. Its component
error is bounded by 10^-18 using exact rational squaring, not binary floats.
The checker tests lower/upper endpoints around these centers with radius
10^-15 for the 82 real P/Y coordinates. Component errors add to less than
epsilon in complex norm. The other 50 Z coordinates remain the full [-1,1].

The explicit cylinder clips these intervals to [-1,1]. Its rational center
is contained, all 132 intervals have strictly positive width, and the cell
is contained in the original root. rejectCanonical and the singleton leaf
certificate both accept. The root, an unresolved branch, and invalid cuts
must not be accepted. Full closed faces are included throughout.

## Bindings and acceptance

Namespace QuantumAlgorithm.MUBReducedCover.Canonical: reconstructFirst_bound,
reconstructOther_bound, reconstruct_targetP/Y, no_feasible_near_targets,
center_accurate, rejectCanonical_sound, cylinder_accepts, centerPoint_mem,
cylinder_positive_width, cylinder_excludes and root_not_accepted.
Modules MUB6CanonicalReconstruction, MUB6CanonicalCenters and
MUB6CanonicalCylinder; strict consumer Tests/MUB6CanonicalCylinderRegression.
Keep trust=0, autoImplicit=false and warningAsError=true. Executable evaluations
are diagnostic; acceptance and exclusion are kernel-checked theorems.

## Remaining research

A single narrow cylinder is not a complete cover. Prove transport under swaps,
phases and permutations before certifying transformed regions. Retain the exact
third-matrix constraints, account for every boundary, and construct actual
certificates for the remaining domain. No optimality or mathematical novelty
is claimed for this local consequence of the source-bound exclusion theorem.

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
