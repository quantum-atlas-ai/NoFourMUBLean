# MUB6: dependency map and next proof steps

The parent endpoint remains arbitrary four-basis nonexistence and N(6)=3.
The current helpers are independent preliminaries, not a claim of completed exclusion.

## Current source layering

The parameterized MUB family, unitary/phase invariance and compact residual
interfaces remain in Foundations. Fixed dimension-six normalizations and the
canonical T0 matrices are source-bound helpers of the 2012 Paper, next to its
finite certificate, actual-vector bridge and qualitative stability result.

Problem-specific four-in-six models, 132/216-coordinate reductions and search
leaf algorithms live in [the branch-local Lean research tree](lean/README.md).
They retain their original theorem names and complete quantifiers, but are not
public library imports. Their nine regression files are retained and checked
separately with the same strict Lean options by check_research.py. Compilation
of a reduction/leaf is not evidence of a complete global exclusion certificate.

G20 gives the exact three-basis lower bound; G21 proves no arbitrary extension
vector for fixed T0; G22 proves a qualitative positive gap and open neighborhood.
None proves arbitrary four-basis nonexistence. The next quantitative task is to
propagate explicit coefficient bounds through the existing finite refutation,
then connect its numerical residual barrier to actual perturbed overlap data.
The older derivations below retain their mathematical provenance; current
physical paths and public/research admission are determined by this section.

## Current mathematical route

See [lossless gauge fixing and the exact polynomial endpoint](routes/phase-gauge-polynomial.md).
G16 now proves arbitrary-family phase normalization and a full six-dimensional iff.
G17 proves the exact unnormalized Hadamard triple and a lossless 85-complex-variable
block formulation. Their code is directly in Foundations/Core, not in the state directory.
All inherited G1-G15 proofs remain available, including the coupled relative-product rules.
G18 now proves an exact further reduction to 66 complex (=132 real) slots.
G19 builds a sound closed-cover kernel on precisely that smaller root and
checks the affine K/L eliminated-last-column modulus obstruction, with no
independent coordinates added for reconstructed entries. Global certificate
generation and exhaustive full-root exclusion remain uncompleted; additional
H affine entries and all coupled Gram/relative-product tests remain necessary.

G20 now closes the exact three-basis lower-bound construction in the original
IsFamily model. G21 closes a genuinely global-in-vector exclusion for the fixed
canonical T0 product triple: no arbitrary complex vector is unbiased to all
18 basis vectors. Its paired Paper result is `McNultyWeigert2012.canonicalUnextendibilityRestricted`;
`CanonicalCertificate` supplies an actually checked finite algebraic refutation,
`CanonicalBridge` derives its inputs from genuine Hermitian overlaps, and the
answer proves the global phase/normalization transport. No unknown certificate
is left as a premise of this restricted result. This is a known 2012 instance,
not an unrestricted four-basis no-go theorem or a novelty claim.

The next meaningful extrapolation is either a certified quantitative neighborhood
of this refuted canonical triple, or source-backed extension to the other T1
product class before classification. G22 proves a qualitative neighborhood, but neither its numeric radius nor the
required full cover is supplied by the compactness argument. Keep the 132-coordinate arbitrary-triple route separate. Fixed-configuration
refutation does not justify restricting the second Hadamard to Fourier or the
third basis to a product form.

## Existing reusable interface

`QuantumAlgorithm.Inner` is conjugate-linear on the left on `QState I`.
`inner_applyGate hU psi phi` preserves it for a genuine unitary matrix.
`normalized_iff_inner_self` and `inner_ket_ket` supply normalization and the standard basis.
The first helper reuses these facts rather than defining a second inner product.
`MUB.IsFamily` quantifies over all complex coordinates and all distinct basis pairs.

## R01: independent audit of the published finite-execution chain

Fix openai/math at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb.
Read the actual TeX execution section, not a secondary summary. It names seven C++
files, proof_run.py, record provenance, complete shard processing and fallback coverage.
An initial graph-cap failure must remain unresolved until the fallback handles it.
The native arithmetic and compiler premises are explicit; a zero exit alone is insufficient.
Pinned root and paper-directory inventories do not expose the named verification directory.
The recursive whole-repository tree is truncated and cannot establish global absence.
Required source/run assets are not acquired; no original computation has been reproduced.

## R02: exact local certificates

Prove |Re z|<=a, |Im z|<=b => normSq(z)<=a^2+b^2. A rational strict upper bound
below 1/6 then excludes an unbiased overlap in that box, without binary64 assumptions.

The checker only excludes centered boxes wholly below the threshold. It cannot
exclude boxes meeting the circle normSq(z)=1/6, and it is not a MUB domain partition.
A future cover must derive each box bound from actual phase constraints and certify
all cells, including boundaries and degenerate branches. No fabricated certificates.

## Next mathematical bridges

1. COMPLETE (local Lean kernel check): the column matrix of arbitrary orthonormal
   columns is unitary (columnMatrix_mem_unitary); its adjoint sends every column
   to the corresponding Ket (normalize_selected_basis). For arbitrary dimension
   and family size, normalization preserves every pairwise unbiasedness contract.
   The six-dimensional four-basis existence statement is *equivalent* to the
   first-basis-Ket formulation (fourBasesExist_iff_firstKet). This is a lossless
   reduction, not nonexistence of the remaining three bases.
2. COMPLETE (local Lean kernel check): translated closed rectangles with rational
   centers and nonnegative rational half-widths have a certified squared-modulus
   upper envelope. The Boolean checker rejects a rectangle only when its exact
   rational upper envelope is < 1/6; a strict comparison treats the circumference
   soundly. The zero-center specialization agrees with the old checker.
   IMPORTANT: this test is one-sided and conservative: a box far outside the
   circle also returns false unless its outer envelope happens to be < 1/6.
3. COMPLETE (local Lean kernel check): a translated closed rectangle has
   lower envelope L=(max 0 (|cx|-a))^2+(max 0 (|cy|-b))^2. A verified rational
   checker rejects rectangles only when L>1/6 and widths are nonnegative.
   Another verified checker combines strict inner (<1/6 upper envelope)
   and strict outer (>1/6 lower envelope) rejection with a sound OR.
   Both conservative checks include rectangle boundaries. Neither claims
   to classify every rectangle: cells overlapping the circle remain open.
4. NEXT: apply the exact box checker to actual MUB complex overlap
   constraints. Establish a reusable binding from first-basis-Ket MUB
   families to every coordinate's exact normSq=1/6, then derive and
   check phase/branch obligations from pinned original mathematics.
   Build a finite cover only from independently inspected genuine
   certificates, including all edges and degenerate cells. Do not
   synthesize a cover or execution record.
5. Acquire and pin the original seven C++ files, proof_run.py, execution archives,
   their actual manifests, complete shard results and fallback outputs. If unavailable,
   retain that specific evidence gap and continue the independently provable bridges.
6. QAtlas metadata identity binding and exact paper-result registration are pending;
   do not mint IDs, write remote services, or prefill covered_by.

## Continuation 4: coordinate-level MUB / certificate connection

COMPLETE (local Lean kernel check): Inner (Ket i) psi = psi i for arbitrary
amplitude vectors, by the existing Inner sum, with conjugation on the left.
For any IsFamily B with B r = Ket, all coordinates in B s (s != r)
have Complex.normSq = 1/d, with no Fourier/finite-phase restriction.
Lean signatures: MUB.inner_ket_eq_coordinate and
MUB.coordinate_normSq_of_ket_basis in Core/MutuallyUnbiased.
A strict regression consumer for d=6,k=4 composes this equality with
ComplexBox.rejectsUnbiased6TranslatedEither_sound: any actual coordinate
inside a certified rejected rational rectangle leads to False.
This is a conditional contradiction only; it does not fabricate a rectangle,
coverage, phase constraint, original C++ run or no-four-MUB result.

NEXT: express and verify the normalized matrices for the other three bases
from any first-Ket witness, including the U*V/U*W/V*W overlap constraints.
Only after that begin a genuine, source-backed phase/region certificate.
Original C++ code, proof_run.py, complete shards, and fallback results remain
unavailable; no end-to-end computational exclusion is claimed.

## Continuation 5: first-Ket witness to three exact unitary matrices

COMPLETE (kernel-checked): conjugate transpose multiplication of the column
matrices has entries equal to the existing Inner between the corresponding
columns. A first-Ket family of four complex MUBs implies a triple of unitary
column matrices U,V,W with exact normSq=1/6 for entries of U,V,W and of
their three relative products UᴴV, UᴴW, VᴴW. By lossless normalization,
an unrestricted four-basis witness necessarily gives such a triple.
Lean bindings are MUB.IsUnbiasedTriple, MUB.unbiasedTriple_of_firstKet,
and MUB.fourBasesExist_imp_unbiasedTriple.
This is a necessary condition only; no converse or global no-go proof
has yet been established. No restriction to any Hadamard subfamily.

NEXT: prove the converse matrix-triple-to-four-MUB reconstruction, then
formalize how an actual sound domain cover would refute any such triple.
In parallel, continue independent inspection of original computation inputs,
especially certificates, complete shards and fallback branches.

## Continuation 6: full three-unitary iff arbitrary four MUBs

COMPLETE (Lean kernel and strict regression): every triple U,V,W meeting
IsUnbiasedTriple yields B 0=Ket, B 1=columns(U), B 2=columns(V),
B 3=columns(W). Proved orthonormality from unitary products and all
six increasing-index overlaps from the U/V/W entry and cross-product
equalities. Nonincreasing unequal indices are covered using complex
inner-product conjugate symmetry; equality cases are excluded by r != s.
MUB.fourBasesExist_iff_unbiasedTriple is an unrestricted equivalence.
Formalized in Core/MutuallyUnbiased.lean with strict regression consumers.
Build and scoped project verifier both EXIT 0; auditor reports 157
declarations, 0 additional axioms and 0 sorryAx. No whole-library rerun.

NEXT: create a sound, separately verifiable certificate API that,
given genuine exhaustive domain partition and verified local exclusion
of every cell, concludes that no IsUnbiasedTriple U V W exists.
Do not postulate the partition or fabricate certificates. Obtain and
audit the original C++ proof_run.py / shards / fallbacks and connect its
real arithmetic and boundary conditions before any global claim.
The arbitrary-four-basis nonexistence and N(6)=3 remain UNPROVED.

No model subagents or independent critic ran in this session. Self-checks and Lean
kernel validation must not be labeled independent human/model review.

## Continuation 7: complete split semantics and a proved search limitation

COMPLETE (Lean module and strict-Test compilation): RationalBoxCover defines
closed rational boxes, both coordinate children, and a structurally recursive
certificate checker. The contains_left_or_right theorem proves real-point
coverage, including the shared face. check_sound requires every leaf and both
children to pass; unresolved leaves and cuts outside the parent are rejected.
No externally asserted list-coverage hypothesis is used.
MUBCover.root_contains embeds all unrestricted IsUnbiasedTriple witnesses in
[-1/2,1/2]^216 using exact component inequalities, not sqrt approximation.
MUBCover.not_fourBasesExist_of_certificate connects a genuinely accepted root
certificate with a proved local rule to the original FourBasesExist proposition.
The certificate remains an explicit INPUT; its existence is not asserted.

COMPLETE (Lean): entry_only_root_never_accepts proves that EVERY finite tree
using only rejectEntry fails to accept this root. A point with all complex
entries sqrt(1/6) survives all unary norm constraints and all closed subdivisions.
flatMatrix_not_unitary separately proves that the surviving point is not a
unitary matrix, so it is NOT a counterexample to the original mathematical claim.
This forbids spending further runs merely deepening an entry-only subdivision.

NEXT: add a sound exact-rational interval enclosure for complex column inner
products over a joint coordinate box. Use the unitary off-diagonal constraint
Inner(col_i,col_j)=0 (i != j) to reject a box when its enclosed real OR imaginary
interval excludes zero. Then extend to all relative-product normSq constraints.
Do not weaken the full predicate or claim root acceptance before a real complete
certificate passes. Original C++/proof_run.py/shards/fallback assets remain pending.

## Continuation 8: six-row real column-overlap interval exclusion

COMPLETE (Lean kernel and strict regression): real_mul_deviation proves a
closed real product enclosure using exact centers/radii; mulLower_sound
casts the rational lower endpoint into a certified real lower bound for
any two coordinates in the current 216-dimensional rational box.
rowRealLower_sound and columnRealLower_sound sum six conjugate-product
REAL components without independently choosing incompatible sample
points. unitary_column_real_zero derives the exact off-diagonal zero
from the EXISTING complex unitary/Inner definitions. rejectColumn_sound
uses strict positivity of the rational lower bound to refute Feasible.
No assumption that an approximate numerical inner product is zero.

rejectCoupled_sound combines this leaf with the existing entry rule,
and not_fourBasesExist_of_coupled_certificate composes it with the
already-proved full-root certificate bridge. This remains conditional
on an ACTUAL accepting certificate; none exists here.

The strict test verifies that the box with each real entry in [1/3,1/2]
and each imaginary entry in [-1/100,1/100] is rejected by coupled
off-diagonal columns, yet contains the EXACT relaxed flat-entry point
of continuation 7; unary entry-norm rejection remains impossible there.
The diagonal i=j is deliberately not rejected, and the full root is
still rejected by no demonstrated coupled certificate.

NEXT: derive a symmetric rational upper bound on real column overlap
and analogous imaginary bounds; add orthogonality constraints for
relative matrices and provably sound cross-matrix normSq intervals,
then obtain genuinely exhaustive finite certificates for all points.
Compare the exact arithmetic and tree semantics to authentic pinned
C++ / proof_run.py / complete shards and fallback material if acquired.
Do not infer the global MUB theorem from local box successes.

## Continuation 9: signed real/imaginary interval exclusion (G14)

COMPLETE (Lean kernel and strict consumers): Using the already proved
real_mul_deviation, mulUpper_sound establishes a rational upper enclosure
of every real-coordinate product over an arbitrary closed joint box.
For each U,V,W column pair, columnRealLower/Upper and
columnImagLower/Upper enclose all six terms of the complex Hermitian
inner product. The imaginary sign follows the actual conjugate-linear
Inner convention: Im(conj(x)*y)=x.re*y.im-x.im*y.re.
unitary_column_imag_zero derives the imaginary equality from genuine
unitarity, not from an assumed phase or numeric approximation.

rejectColumnBilateral_sound accepts ONLY a distinct-column pair and
a strictly positive lower or negative upper bound for either overlap
component. Its failure to accept a region says nothing about feasibility.
rejectCoupledBilateral preserves existing entry-norm leaves, and
not_fourBasesExist_of_bilateral_certificate remains conditional on a
genuinely accepted FULL-ROOT tree. No accepted root tree has been found.

Strict consumers prove two specific improvements over G13: a closed
box with uniformly opposite-signed real columns is rejected by the
new REAL upper bound, and one with +Re versus +Im columns is
rejected by the new IMAG lower bound. In BOTH boxes the G13
positive-real-only checker returns false. The reversed imaginary pair
has a strictly negative upper bound, proving sign-convention consistency.
The full root and diagonal column pair remain unaccepted.

NEXT: bound the entries of UᴴV, UᴴW and VᴴW with exact real/imag
intervals derived from *all* participating matrix entries, then add
sound normSq=1/6 exclusion rules for these products. Joint coverage
of all feasible phases and degenerate regions, external execution
assets, and an accepted whole-root certificate remain open.

## Continuation 10: derived cross-matrix complex intervals (G15)

COMPLETE (Lean kernel and strict regression): define the actual relative
entry R(m,n,i,j) = (A_mᴴ A_n)[i,j], where A_0=U, A_1=V and A_2=W.
Prove its real and imaginary parts equal the full six-row signed
conjugate-product sums. The proofs use the original QAtlas Inner
convention; relative matrices are derived, NEVER independent coordinates.

For any joint 216-real-coordinate closed rational box, proved two-sided
exact rational enclosures of Re R and Im R using the prior G13/G14
mulLower_sound/mulUpper_sound at every row and every closed face.
Their rational midpoint/half-width feeds the previous sound
ComplexBox.rejectsUnbiased6TranslatedEither checker: an accepted
inner or outer normSq test excludes precisely the required value 1/6.
The Feasible bridge proves this exact equality for each of the three
strictly ordered matrix pairs (U,V), (U,W), (V,W); equal/reversed
pair labels cannot trigger an accepting new rule.

MUBCover.rejectRelative_sound checks the entire implication; the tagged
ExtendedWitness and rejectExtended_sound retain G14 unary/column tests.
not_fourBasesExist_of_extended_certificate connects an ACTUAL accepting
full-root certificate to the original FourBasesExist goal. It does NOT
supply, assert or assume that any such root certificate exists.

Strict consumers cover all three matrix pairs on a small rejected
closed box, invalid/equal order, a root that remains undecided, and
a signed box whose individual entries remain compatible with 1/6 but
whose relative product cannot be 1/6. Both directions of the exact
rational normSq exclusion (inside and outside the target circle) occur.
All new critical #print axioms show only the permitted standard trio.

Local strict build: EXIT 0; unified local project verifier EXIT 0,
367 declarations checked, 0 stray axioms, 0 sorryAx, 0 failures.
This is NOT full-library integration, original source execution,
independent review, or a proof of N(6)=3.

NEXT: combine cross-matrix norm intervals with nontrivial coupled
orthogonality and normalization bound propagation; investigate finite
exact cover generation/checking without losing any boundary or
fallback branch. Avoid claiming a viable full-root certificate until
one is actually generated AND checked. Resume authentic preprint
execution-source provenance (seven C++ files, proof_run.py, complete
shards and fallback artifacts); no such run materials were acquired
this round.

## Continuation 11 / G18: exact 132-real-variable reduction

COMPLETE in Lean module TASK/task-pursue-mub6-581/lean/MUB6Research/ComplexHadamardLinear.lean:
hadamard_reverse_gram proves Aᴴ A = 6I implies A Aᴴ = 6I for a
square 6×6 complex matrix, using the existing normalized-unitary iff.
hadamard_row_sum_zero and hadamard_column_sum_zero derive genuine
complex row/column orthogonality equations when their dephased
first row/column is one. Every internal H row and column has sum -1;
every nonfirst K/L row has full six-entry sum zero.

fillFirstRows reconstructs five H internal last-column entries;
fillOtherRows reconstructs five last-column entries each of K and L.
fillFirstColumns reconstructs four remaining H entries using the
independent column equations; the last corner is not an independent
unknown. Each reconstruction has a kernel-checked left-inverse under
the proven Gram consequences; no variable-dependent division occurs.

fourBasesExist_iff_linear140 first proves an unrestricted iff to 70
complex variables; linear140_first_column_sums justifies four more
eliminations; fourBasesExist_iff_linear132 closes the exact iff to
16+25+25=66 complex, or 132 real, coordinate slots. The final
ReducedHadamardSystem132 explicitly calls the unchanged complete
ReducedHadamardSystem, so no unit-circle/Gram/cross-product equation
is dropped. reduced132_normSq and reduced132_component_bounds prove
all 66 retained variables are EXACTLY unit-modulus and lie in the
closed rational search cube [-1,1]^132. This is a valid bounding
cube, NOT a completed infeasibility certificate. The strict regression
checks the final iff, extraction, forced row/column equations, unit
bounds and 132 count; prints key axioms.

NEXT: define an exact rational certificate/real polynomial checker on
this tighter space without losing the forced-entry dependencies.
Develop source-backed global exclusion, covering all continuously
varying phases and boundary strata; obtain authentic execution
artifacts and missing fallback data. A lossless reduction does NOT
prove infeasibility; N(6)=3 and the parent endpoint remain UNPROVED.

## G19: exact closed cover on the smaller system

COMPLETE (Lean kernel and strict regression): MUBReducedCover.Reduced
stores only the H 4×4, K 5×5 and L 5×5 arrays of G18. The
MUBReducedCover.Feasible predicate is definitionally the FULL unchanged
MUB.ReducedHadamardSystem132. The 132 real/imag coordinates are in
the closed rational root [-1,1]^132 by reduced132_component_bounds.
The generic not_fourBasesExist_of_certificate invokes the proved
RationalBoxCover.check_sound and fourBasesExist_iff_linear132; it
REQUIRES a checked accepting whole-root finite tree and a proved
sound leaf rule, not an asserted cover or a numerical search report.

The initial new leaf uses the eliminated sixth column of a nonfirst
row of either K or L. Exact reconstruction gives z = -(Σ_{j<5} y_j)
and the retained full predicate gives normSq z = 1. Hence the
real and imaginary sums EACH lie in [-1,1]. Their rational endpoint
sums over a closed joint box are proven lower/upper bounds, so a
strictly positive gap beyond either endpoint certifies exclusion.
The four Boolean rejection branches are Re lower>1, Re upper<-1,
Im lower>1 and Im upper<-1, all computed over exact ℚ.
Boundary equality is deliberately NOT rejected. No independent
last-column coordinates or approximation assumptions are introduced.
FQNs: root_contains, missing_last_normSq,
missing_last_component_bounds, rowLower_sound, rowUpper_sound,
rejectMissingLast_sound, not_fourBasesExist_of_missing_last_certificate.
The strict consumer includes positive and negative real cases, an
imaginary case, an exactly touching case, an untouched L witness
and a nonaccepting full root.

This is a LOCAL algebraic-obstruction checker, not a root certificate:
the 132-dimensional search still needs omitted H row/column
unit-circle constraints, all Hadamard Gram equations, relative
K/L/H squared overlaps, gauge boundaries and an ACTUAL globally
accepted certificate. Full original source-run reproducibility
and N(6)=3 remain unverified/unproved.

## G22: from exact canonical exclusion to an open exclusion neighborhood

For a coefficient family B and candidate vector psi, let R(B,psi) be the sum
of the squares of all deviations normSq(Inner(B_rj,psi))-1/d. The finite sum
is jointly continuous and nonnegative; it vanishes exactly when every overlap
equation holds. The closed coordinate-sup unit ball is compact in finite
complex dimension and contains every normalized quantum state.

The completed canonical no-vector theorem makes R strictly positive on this
compact ball. The attained minimum gives a uniform epsilon>0. Applying the
compact tube lemma to {Bcanonical} times the ball produces an open coefficient
neighborhood in which no candidate in the ball is a common unbiased vector.
Every hypothetical fourth-basis column is normalized, hence lies in this ball.
Thus canonical_no_four_nearby excludes a whole neighborhood of ordered triples,
including nonproduct perturbations, without restricting the fourth vector.

The generic interface is MUBRobustExtension; the concrete consumer is the paper
module CanonicalStability. This is a qualitative compactness corollary, not a
claim of mathematical novelty, a numerical radius or a completed global cover.

Next obtain an explicit error/radius bound. A finite polynomial refutation
identity can bound residuals if its coefficient multipliers are bounded on a
certified candidate domain; the phase-normalization denominator and small-first-
coordinate cases must be handled explicitly. No such numerical certificate is
yet supplied. A local open neighborhood does not cover arbitrary Hadamard triples,
so the original full four-MUB nonexistence and N(6)=3 obligations remain.

## Explicit numerical continuation of the canonical certificate

The quantitative proof is source-bound: its 56-step algebraic dependency graph
produces C=93429342244 via exact triangle/multiplication bounds. For flat vectors,
perturbed unnormalized matrix entries within δ produce overlap errors≤108δ;
choose δ=1/(216C). Allowing all three normalized bases to vary uses the unitary
from the first basis, a factor7 coefficient bound and inverse normalization≤3;
τ=δ/21=1/423795496418784 excludes four MUBs in this closed neighborhood.
This supplies a concrete nonproduct region, not the unrestricted global endpoint.
The next missing bridge is translating such certified regions into the exact
132-coordinate cover domain while handling gauge symmetries and boundaries.
The constant is conservative; improving it or generating an actual global cover
requires new evidence. The historical qualitative G22 remains valid.

## G24: all nine affine H-boundary circles in the 132-real model

In the exact G18 reconstruction the 4×4 free H corner P forces eight
non-corner internal boundary entries `-1 - Σ_{j<4} P[i,j]` (four rows)
and `-1 - Σ_{i<4} P[i,j]` (four columns), as well as the ninth corner
`3 + Σ_{i,j<4} P[i,j]`. All nine have normSq exactly 1 under the full
ReducedHadamardSystem132, independently of any hypothetical covering tree.
Their closed rational enclosures give two-sided unit-circle tests with
strict inside/outside inequalities; boundary contact never suffices.

The row/column witness is orientation×Fin4; its finite interval sums
range over only the relevant four P entries. The coupled corner interval
ranges over all 16 entries. HCompleteWitness preserves the prior K/L
missing-column leaf and both H-boundary branches; accepting a full-root
certificate remains a premise, not an asserted generated certificate.

A concrete checkerboard P of exact ±1 entries has unit-modulus retained
entries and each row/column sum zero, hence all eight H boundary entries
have modulus one. Yet the corner equals 3 (squared modulus 9), so a
closed singleton P-box is rejected only when the coupled corner constraint
is added. This is a test of strictly stronger *local* inference, not a
full-132-cube contradiction. The missing whole-domain coverage still
requires Hadamard Gram and cross-matrix constraints as well as source-
verified certificates on every branch and equality boundary.
