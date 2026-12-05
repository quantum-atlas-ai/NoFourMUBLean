# Pursue: S4-OPEN-MUB6 (research following #581)

- Topic: mub6-581-local; workspace: /home/timidly/qatlas-workspaces/pursue-581.
- Main baseline: 1a23a155ea84e809f35eee1917356c39880dd0e7.
- Input PR head: 34ad2191370cc6c6aa145db2a1b2c3d951d1d6e4.
- Parent card: docs/open-questions/S4-OPEN-MUB6.md.
- Output class: independent verification and formalization, not a first-solution claim.
- User authorization: commit and push this research branch; maintain one Draft research PR.
- Preserve existing research and concurrent work; no direct main writes, auto-merge or releases.
- Mathematical contracts/routes remain here; routine execution evidence belongs to the same PR.
- Historical .local/state checkpoints are not the continuation authority and are no longer updated.

## Primary continuation: original global proof audit

The priority is the fixed OpenAI global proof and its original computation evidence,
not continued expansion of the distinct Sun no-third route. Reuse the user's
validated original Fourier certificates and lower-bound source. The full endpoint
and all earlier results are preserved. See [global-proof-first](routes/global-proof-first.md)
for the A/B/C dependency map, G29 shared-source two-six-clique contract and remaining
execution obligations. Stage evidence and environment limits belong to PR603.

## Current physical ownership

The original mathematical FQNs/quantifiers below are preserved. Historical file
labels are superseded by [the branch-local Lean layout](lean/README.md).
Six-dimensional model/gauge/132-coordinate/leaf-checker research and its nine
regressions are in lean/MUB6Research, outside the admitted library graph.
The canonical T0 construction/normalization are in the existing 2012 Paper.
Only dimension-parameterized MUB interfaces and genuinely generic bounds remain
in Foundations. check_research.py checks the preserved research separately.

## Unchanged parent endpoint

Exclude arbitrary four orthonormal bases in C^6 with squared overlaps 1/6 for every
pair of distinct bases and every pair of columns. Combine with an exact three-basis
construction to obtain N(6)=3. No Fourier-family or finite-phase restriction, float
tolerance, or assumed certificate replaces this endpoint. The parent is not proved;
no axiom or placeholder for its conclusion is introduced.

## Initial helper contracts (not a reduced parent endpoint)

G1: For all d,k, all families of d columns in C^d, and every unitary U, applying U
to every column preserves and reflects all orthonormality and pairwise squared-overlap
constraints. Reuse QuantumAlgorithm.Inner and ApplyGate; no new inner-product model.
G2: For z:C, a,b:R, |Re z|<=a and |Im z|<=b imply normSq(z)<=a^2+b^2.
G3: An exact rational checker accepting a^2+b^2<1/6 excludes normSq(z)=1/6 for
all z in the corresponding closed centered box. No float or native_decide.
Validation: real module builds, strict regression consumers and axiom inspection.
Residual: global coverage, actual certificates, arithmetic and final-basis bridges.

## Lean bindings and reproducible helper validation

G1: QuantumAlgorithm.MUB.isFamily_applyCommonUnitary_iff in
QuantumAlgorithm/Foundations/Core/MutuallyUnbiased.lean.
The signature quantifies over arbitrary d,k,U,B and requires U in Matrix.unitaryGroup.
The IsFamily predicate includes orthonormal columns and every distinct pair, not one pair.
G2: QuantumAlgorithm.ComplexBox.normSq_le_of_abs_le in
QuantumAlgorithm/Foundations/Polynomial/ComplexBoxExclusion.lean.
G3: QuantumAlgorithm.ComplexBox.rejectsUnbiased6_sound in the same module.
Its only geometric premises are the two actual component bounds; checker acceptance
is a rational inequality, not an assumption of the desired MUB nonexistence result.
Consumer: TASK/task-pursue-mub6-581/lean/MUB6Research/Tests/MUB6PursueRegression.lean; Tests warnings are errors.

```bash
qatlas-lake build QuantumAlgorithm.Foundations.Core.MutuallyUnbiased \
  QuantumAlgorithm.Foundations.Polynomial.ComplexBoxExclusion Tests.MUB6PursueRegression
```

## Additional validated local helper contracts (2026-10-10)

G4: The matrix whose columns are an arbitrary d-column orthonormal family is
unitary. QuantumAlgorithm.MUB.columnMatrix_mem_unitary; its action on each Ket
recovers that column (applyGate_columnMatrix_ket).

G5: For arbitrary k,d and any r : Fin k, a common unitary sends B r to Ket and
preserves IsFamily. QuantumAlgorithm.MUB.normalize_selected_basis. In C^6, this
gives an exact equivalence between FourBasesExist and existence of a family with
B 0 = Ket: QuantumAlgorithm.MUB.fourBasesExist_iff_firstKet.
No inverse implication requires an external existence assumption beyond its own
right-hand witness. These are reduction lemmas, not the no-four-MUB theorem.
Strict consumer examples and axiom reports: TASK/task-pursue-mub6-581/lean/MUB6Research/Tests/MUB6PursueRegression.lean.

## G6: translated rational closed-box exclusion (2026-10-10 continuation 2)

For every complex z and real center (cx,cy), the component inequalities
|Re z - cx| <= a and |Im z - cy| <= b imply
normSq z <= (|cx|+a)^2+(|cy|+b)^2, with closed boundaries included.
The rational checker rejects invalid negative radii and accepts only when the
exact rational right-hand side is strictly below 1/6; a passing box then excludes
normSq z = 1/6. No dependence on binary floats or finite-cover claims.
Bindings: ComplexBox.normSq_le_of_translated_abs_le,
ComplexBox.rejectsUnbiased6Translated and
ComplexBox.rejectsUnbiased6Translated_sound. For nonnegative radii,
ComplexBox.rejectsUnbiased6Translated_zero proves compatibility with G3.
Strict Tests include both signs of translated centers, edges/corners, invalid
radii, and excluded outer-center test cases. No global covering data is supplied.

## G7: translated exterior and combined rational exclusion (2026-10-10 continuation 3)

For every complex z with |Re z-cx|<=a and |Im z-cy|<=b, the squared
modulus is at least (max 0 (|cx|-a))^2 + (max 0 (|cy|-b))^2.
The exact rational exterior checker requires nonnegative radii and a
strictly greater-than-1/6 lower envelope; a passing box excludes every
normSq(z)=1/6 point, including all boundary points. An OR-combined
checker admits either the existing strict interior-upper-envelope or
new strict exterior-lower-envelope proof without weakening either.
Bindings: ComplexBox.normSq_ge_of_translated_abs_le,
ComplexBox.rejectsUnbiased6TranslatedOutside_sound and
ComplexBox.rejectsUnbiased6TranslatedEither_sound. Strict Tests cover
accepted exterior boxes, conservative near-circle rejection, negative
radii, combined acceptance in both regions, and quantified soundness.
This remains a local rectangle lemma, not a covering certificate or a
MUB matrix obstruction. Exact equality at either threshold is rejected.

## G8: computational-coordinate bridge to box exclusion (2026-10-10 continuation 4)

For arbitrary dimension d, family size k, and any specified basis r which is
exactly Ket in the existing QState model, every column j of every distinct
basis s has its coordinate i satisfying normSq(B s j i) = 1/d. The
hypothesis is the complete IsFamily contract, not a restricted Hadamard family.
The elementary equality Inner (Ket i) psi = psi i is proved from the existing
conjugate-linear Inner API, not postulated.
Bindings: MUB.inner_ket_eq_coordinate, MUB.coordinate_normSq_of_ket_basis.
For d=6 and k=4, the strict Tests consumer combines this with
ComplexBox.rejectsUnbiased6TranslatedEither_sound to derive False
from an accepted exact rational rectangle enclosing an actual MUB coordinate.
This does not assert any such rectangle exists or covers all possibilities.
Real module/strict-Test build and project local audit are required.

## G9: Three-unitary necessary condition (2026-10-10 continuation 5)

For four complex MUBs in dimension six with first basis Ket, the
remaining column matrices U, V, W are unitary and satisfy six overlap
conditions: all entries of U, V, W, UᴴV, UᴴW, VᴴW have normSq = 1/6.
An unrestricted four-basis witness implies existence of such a triple
via the earlier lossless first-basis normalization.
Lean bindings: MUB.columnMatrix_conjTranspose_mul_apply,
MUB.IsUnbiasedTriple, MUB.unbiasedTriple_of_firstKet,
MUB.fourBasesExist_imp_unbiasedTriple.
This proves the necessary direction only, not an equivalence.
Strict regression and local audit passed. Converse and global coverage
remain outstanding.

## G10: exact converse and equivalence (2026-10-10 continuation 6)

For any arbitrary U,V,W satisfying the complete IsUnbiasedTriple contract,
reconstruct B(0)=Ket and B(1..3)=the columns of U,V,W.
Prove OrthonormalColumns for all four B(r), and normSq(Inner(B r i)(B s j))
=1/6 for every r != s, including reverse pairs and all six coordinates.
The reverse-pair bridge uses conjugate symmetry of squared complex norm.
Lean bindings: MUB.orthonormalColumns_of_unitary, normSq_inner_comm,
inner_matrixColumns, familyOfUnbiasedTriple,
familyOfUnbiasedTriple_orthonormal, familyOfUnbiasedTriple_ordered,
isFamily_of_unbiasedTriple, fourBasesExist_iff_unbiasedTriple.
The Iff is unrestricted and lossless: NO Fourier, finite-phase,
approximation, or extra hypothesis beyond the exact three-unitary condition.
Actual strict Tests and local axiom/paired audit passed.
This is an equivalence, NOT nonexistence of any such triple.

These uncommitted/untracked working-tree checks do not constitute final integrated
whole-project acceptance. Formal source aggregation, metadata binding and authorized
versioning remain distinct obligations before any upstream-ready claim.

## G11: exhaustive rational split-certificate kernel (continuation 7, frozen scope)

Prove coverage for closed rational boxes split along any coordinate, retaining
both boundary faces. Define a finite tree with leaf, split, and unresolved nodes;
its executable checker rejects unresolved nodes, out-of-box cuts, or either failed
child. Prove acceptance excludes every feasible point in the root whenever the
supplied local leaf rule is sound. No externally asserted coverage hypothesis.
Instantiate the coordinates with all 216 real/imaginary entries of arbitrary
U,V,W, prove every IsUnbiasedTriple lies in [-1/2,1/2]^216, and connect accepted
root certificates to NOT FourBasesExist via G10. Supply the existing exact-rational
entry rectangle rule as one sound leaf rule. No actual full-root certificate is
claimed: entry norms alone do not encode the cross-matrix obstruction.
Paths: Foundations/Polynomial/RationalBoxCover.lean and MUB6CoverCertificate.lean;
strict consumer: TASK/task-pursue-mub6-581/lean/MUB6Research/Tests/MUB6CoverCertificateRegression.lean.
Required tests: successful local split, missing child, invalid cut, ambiguous
root, boundary coverage, root embedding and conditional original-mission consumer.
Existing source and Tests remain unchanged. Original execution, stronger polynomial
leaf rules and an actually accepted global certificate remain explicit obligations.

## G12: certify the limitation of the entry-only rule (continuation 7)

Before extending the search, prove that NO finite split certificate using only
rejectEntry can accept the full root. Exhibit an exact point with every complex
entry equal to sqrt(1/6), which lies in the root and satisfies every entry-norm
constraint; it is not a unitary/MUB witness. Tree coverage forces some leaf to
retain this point, so the entry-only checker cannot reject every leaf.
This is an algorithmic limitation, NOT a counterexample to the MUB endpoint.
Path: TASK/task-pursue-mub6-581/lean/MUB6Research/MUB6EntryOnlyLimitation.lean. Strict tests must
consume the quantified no-acceptance theorem, not only a few shallow trees.

## G13: joint-box real column-orthogonality exclusion (continuation 8)

For any full 216-coordinate closed rational box and selected distinct columns
of U, V, or W, compute an exact rational lower bound for the REAL PART
of their Hermitian inner product using all six rows jointly. The bound
must be derived from actual box endpoints and proved sound for every
complex matrix triple in that box (including faces). A strictly positive
lower bound certifies failure of unitary column orthogonality, and may
be used as a new leaf rule in the G11 tree with the existing entry rule.
Retain the actual Feasible triple model, no phase restriction or float.
Strict Tests must exhibit a rational joint box accepted by this new rule
while entry-only rules cannot reject the exact relaxed flat point.
No complete root certificate is asserted; reverse/imaginary bounds and
all relative-matrix constraints remain future work.

## G14: bilateral real/imaginary column-overlap leaf checks (continuation 9)

For arbitrary closed 216-coordinate rational boxes, prove an exact rational
UPPER enclosure of every product of two real coordinate variables.
Combine product lower/upper endpoints to enclose BOTH real and imaginary
parts of the six-row Hermitian overlap of any distinct columns in any of
U,V,W. Treat every closed face inclusively; only strict separation from
zero may allow rejection. Verify both lower-positive and upper-negative
branches for each component; the rejected diagonal i=j must remain false.
Use the actual conjugate-linear QuantumAlgorithm.Inner convention, not a
floating-point surrogate. Extend the G13 leaf vocabulary while retaining
its entry-norm checks, with a sound conditional G11 full-root certificate
consumer. Include strict regression consumers for a box of uniformly
negative real column overlaps, a positive imaginary overlap, and a
conservative root rejection case. These are LOCAL certificates, not a
complete global exclusion. The source under development is
TASK/task-pursue-mub6-581/lean/MUB6Research/MUB6ColumnBilateral.lean, with consumer
TASK/task-pursue-mub6-581/lean/MUB6Research/Tests/MUB6ColumnBilateralRegression.lean. G11-G13 remain unchanged.

## G15: exact relative-unitary overlap intervals (continuation 10)

For any closed rational 216-coordinate box and selected DISTINCT ordered
matrices m<n among U,V,W, derive verified rational lower and upper bounds for
both components of each entry (A_mᴴ A_n)_{ij}. Include every row and both
real and imaginary product terms, preserving conjugate-linearity and closed
boundary faces. Convert these bounds to a center/radius pair and apply the
previous exact rational normSq=1/6 rejection theorem. Prove each accepted
leaf contradicts the real IsUnbiasedTriple product constraints without
assuming approximate independence of relative-product entries.
Extend the existing G14 witness to a tagged relative witness; retain the
G14 unary and column-orthogonality rules and the conditional full-root
certificate interface. Strictly reject unsupported/reversed matrix indices
and equality/touching boxes. Add true/false regression consumers and
#print axioms; validate through documented local project entry.
No synthetic accepting ROOT certificate or full-four-MUB theorem is asserted.
The original execution assets remain unacquired and unverified.

## G16: lossless phase gauge for arbitrary MUB families (interactive continuation)

Prove arbitrary per-column unit-scalar rephasings and a common coordinate
unit-scalar rephasing preserve the complete IsFamily contract. For a first-Ket
family and positive real q with q^2=1/d, construct another first-Ket family
whose every nonstandard basis vector has coordinate a equal to q and whose
selected nonstandard basis has its a-th column identically q. No divisions
by possibly zero entries: all phase factors are justified using the exact
unbiased norm constraint and q>0. Specialize to d=6,k=4 and q=sqrt(1/6),
proving a bidirectional equivalence with the original FourBasesExist.
This is a gauge fixing, not a Hadamard-family restriction or nonexistence.
Source route: fixed preprint build/sections/seed.tex, seed:equivalences and
seed:dephasing-formula; all formal claims are proved independently here.
Reusable parameterized module: Foundations/Core/MutuallyUnbiasedGauge.lean.
Strict consumer: TASK/task-pursue-mub6-581/lean/MUB6Research/Tests/MUB6GaugeRegression.lean. Preserve all previous
research files, including inherited G15, without claiming them as new work.

## G17: radical-free dephased Hadamard triple formulation (interactive)

Scale normalized matrices by 1/sqrt(1/6). Prove the resulting full existence
problem is equivalent to three arbitrary complex matrices H,K,L with
Aᴴ A = 6 I for each A, normSq of every entry equal to 1, and normSq of
every entry of HᴴK,HᴴL,KᴴL equal to 6. First rows of all three and the
first column of H are exactly 1. The resulting constraints contain integer
coefficients only; the square root is confined to the proved equivalence map.
Do not assert feasibility or infeasibility. Test the normalization constants
(especially relative-overlap squared factor 1/36) and both directions.
Reusable module: TASK/task-pursue-mub6-581/lean/MUB6Research/ComplexHadamardTriple.lean.
This connects G16 to an exact polynomial-search domain rather than counting
more leaf checks as evidence of global progress. Source: seed:extendibility,
with the three-matrix normalized contract already established in this branch.

## G18: exact linear elimination to 132 real coordinates (continuation 11)

For arbitrary dephased complex Hadamard H,K,L with the FULL IsHadamardTriple
contract, prove that AᴴA=6I also implies AAᴴ=6I. With the first rows equal
to one, every nonfirst row has exact complex sum zero; the first column
of H additionally forces every nonfirst column sum zero. Use these exact
equations to reconstruct without division five internal H row endpoints,
ten K/L row endpoints and four further H column endpoints. The final
independent variables are H's 4×4 internal block and K/L's two 5×5
blocks: 16+25+25=66 complex entries, or 132 real coordinate slots.

The final theorem must be a two-way equivalence from unrestricted
MUB.FourBasesExist to a predicate that reconstructs every omitted entry
and RETAINS all original Gram, unit-modulus and pairwise overlap equations.
It may not assert that the 132-dimensional feasible set is nonempty or
empty. Fixed row/column equalities and the dimension count are structural
normalizations, not a false reduction of the original endpoint.

Code: TASK/task-pursue-mub6-581/lean/MUB6Research/ComplexHadamardLinear.lean, with strict consumer
TASK/task-pursue-mub6-581/lean/MUB6Research/Tests/MUB6LinearRegression.lean. Require direct Lean build, local
unified audit, axiom whitelist and provenance logging. Full-project
integration and an accepting global certificate remain separate goals.

## G19: lossless 132-real closed-cover kernel and affine last-column leaf (run 12)

Define a 132-real search coordinate family consisting EXACTLY of the
16 H 4×4, 25 K 5×5 and 25 L 5×5 retained complex variables of G18.
Prove every unrestricted four-MUB candidate maps into the closed
[-1,1]^132 root and that an ACTUALLY accepted closed-split certificate,
for any kernel-sound local leaf rule, contradicts FourBasesExist.
No independent variables are introduced for previously eliminated entries.

As a first coupled local rule, for each nonfirst row of K or L,
the eliminated sixth column equals minus the sum of its five retained
complex entries and has exact squared modulus one. Form exact rational
lower/upper enclosures of both components of this five-term sum from
the JOINT closed 132-coordinate box. Reject only if an entire interval
is strictly outside [-1,1] in real OR imaginary component; equality
at ±1 must not reject. Formally prove soundness for all feasible models
and all box boundary points, then bridge accepted WHOLE-ROOT trees
back to the original arbitrary-four-basis proposition.

Code: TASK/task-pursue-mub6-581/lean/MUB6Research/MUB6ReducedCover.lean.
Strict consumer: TASK/task-pursue-mub6-581/lean/MUB6Research/Tests/MUB6ReducedCoverRegression.lean.
Regression covers all 132 coordinates, accepted real positive/negative
and imaginary boxes, the other-matrix witness, conservative root,
touching threshold and conditional original-endpoint consumer.
THIS RULE ONLY SEES K/L reconstructed last columns: first-H affine
rows/columns, full Gram/relative-products and an accepting global
certificate remain further obligations. No N(6)=3 claim.

## G20: exact canonical product three-basis construction

Freeze the explicit 2×3 product construction with omega=(-1+i*sqrt(3))/2:
H = [[1,1],[1,-1]] tensor F3, K = [[1,1],[i,-i]] tensor diag(1,omega,omega)*F3.
Prove H*H=K*K=6I, every entry has normSq 1, and every H*K entry has normSq 6.
Here stars mean conjugate transpose, not unstarred multiplication.
The actual normalized columns, together with Ket, must satisfy existing
MUB.IsFamily with k=3,d=6. This is the known lower-bound construction,
not novel mathematics, and not a proof of arbitrary-four-basis nonexistence.
Source: tensor-product construction in McNulty–Weigert review 2410.23997v2,
Section 6.2. Code: QuantumAlgorithm/Papers/OnTheImpossibilityToExtendTriplesOfMutuallyUnbiasedProductBasesInDimensionSix2012/CanonicalProductBases.lean; strict consumer required.

## G21: one canonical product triple has no unbiased extension vector

For the FIXED H,K of G20, rule out any z:C^6 having all normSq(z_i)=1
and normSq(Inner(H_col_j,z))=normSq(Inner(K_col_j,z))=6 for every j.
No product-state restriction may be imposed on the extension vector.
Normalize z_0=1 by a proved unit global phase; then verify explicit finite
polynomial identities ending in 1=0. Computer algebra proposes identities,
but Lean checks every arithmetic identity and the bridge from actual overlaps.
This is a restricted instance of McNulty–Weigert 1203.6887v2 (2012), not a
new nonexistence theorem for all triples. Do not assume a passing global
certificate or infer arbitrary four-MUB exclusion from this fixed configuration.
A finite exact refutation should serve as a nonvacuous certificate benchmark.

### G21 public binding and original-vector bridge

Paired statement: `QuantumAlgorithm.Papers.McNultyWeigert2012.CanonicalUnextendibilityRestricted`.
Answer: `QuantumAlgorithm.Papers.McNultyWeigert2012.canonicalUnextendibilityRestricted`.
Both live under `Papers/OnTheImpossibilityToExtendTriplesOfMutuallyUnbiasedProductBasesInDimensionSix2012/`.
The final statement quantifies over every `ψ : QState (Fin 6)` and rejects all
18 simultaneous exact overlap equations with `MUBProduct.bases`.
From the Ket equations derive normSq(ψ_i)=1/6; setting c=6*conj(ψ_0)
gives normSq(c)=6, z_i=c*ψ_i, z_0=1 and normSq(z_i)=1.
`no_flat_extension` supplies the actual Hermitian-overlap inputs to the checked
finite identity `MUBCanonicalCertificate.no_solution`; no external proof flag,
finite grid, product-state premise, or unproved certificate is part of the answer.
Strict consumer: `ci/Tests/MUB6CanonicalRegression.lean`, including a full
four-basis family with these fixed first three bases as an impossible case.
The original source's T1 class, product-triple classification, arbitrary four-MUB
exclusion and any quantitative neighborhood guarantee are NOT included in G21.

## G22: compact residual gap and open-neighborhood nonextendibility

For a finite complex coefficient family, define the sum of squared deviations
of all unbiased-overlap equations from 1/d. Prove nonnegativity, vanishing iff
ALL equations hold, and joint continuity in the family and candidate vector.
A compact nonempty candidate set with no exact common unbiased vector has a
strictly positive uniform residual lower bound. By a proved compact tube
argument, nonextendibility on a compact set persists in some positive-radius
coefficient-sup-metric neighborhood of the original family.

Instantiate with the actually proved canonical T0 triple and the closed unit
coordinate ball. Show normalized quantum states lie in this ball, giving an
open family neighborhood with no normalized common unbiased vector.
This is a compactness corollary, NOT a novelty claim, a computed radius, an
explicit finite cover, or exclusion of every arbitrary three-basis family.
The generic interface belongs in Foundations/Core/MUBRobustExtension.lean;
the fixed-paper consumer belongs with the McNulty–Weigert2012 Papers results.
Strict Tests must consume both the positive residual and neighborhood result.

## G23: explicit coefficient-radius exclusion around the canonical T0 triple

Use the existing fixed T0 matrices, the original IsFamily/Inner model and the
actual finite algebraic refutation, not an assumed nonzero gap or cover oracle.
The scalar replay bounds all 15 polynomial residuals by η and derives
1 ≤ 93429342244 * η under r²=3, ‖r‖≤2 and the stated unit coordinate bounds.
The physical bridge must instantiate r=√3, x_i=z_i, y_i=conj(z_i), with z_0=1
and normSq(z_i)=1. It must use actual Hermitian overlaps, not arbitrary residual data.

For two unnormalized matrices within δ=1/20180737924704 of H,K in each complex
entry, prove no vector can satisfy all unit-coordinate and unbiased-overlap
constraints. Derive the exact perturbation bound 108δ and the contradiction
93429342244*(108δ)=1/2. Then remove the exact first-basis requirement: for any
B : Fin 4 → Fin 6 → QState (Fin 6), if all coefficients of its first three
bases are within τ=1/423795496418784 of MUBProduct.bases, prove ¬ IsFamily B.
A common unitary from B's first basis, derived from its actual orthonormality,
changes the coefficient discrepancy by at most a factor7; removing the existing
normalization costs at most3, and 21τ=δ. No product form is assumed for B.

Bindings: namespace Papers.McNultyWeigert2012.Quantitative, public
certificate_barrier, flat_residual_barrier, no_unbiased_vector_within_radius,
canonical_no_four_within_explicit_radius. These source-bound quantitative
corollaries live in the 2012 Paper, not Foundations. Strict consumer:
ci/Tests/MUB6QuantitativeRegression.lean. Candidate generators/failed trials
remain scratch; they do not become trusted proof inputs. The constant is
conservative, not claimed optimal or previously unknown. Arbitrary four-basis
exclusion outside this explicitly bounded neighborhood remains open in this task.


## G25: actual rational canonical cylinder in the reduced search domain

Frozen mathematics and exact bindings: [canonical-cylinder](routes/canonical-cylinder.md).
This connects G18/G19 to G23 with affine error factors16/5, exact rational centers,
an accepted nonempty positive-width closed cylinder and all50 Z coordinates free.
No Foundation/Paper reclassification, weakened feasibility or asserted full-root certificate.

## G26: continuous candidate coverage and six-column Gram obstruction

Frozen scope and representation: [graph-gram-obstruction](routes/graph-gram-obstruction.md).
The native complete-cover evidence and Lean finite/analytic bridges are separate.
Repeated ray labels and arbitrary unit column phases must be retained.

## G27: direct rational polynomial certification of continuous angle domains

Frozen scope: [direct-domain-separation](routes/direct-domain-separation.md).
Finite acceptance must connect actual closed domains to normalized Gram gaps,
including different vectors in repeated domains. Candidate completeness remains separate.

## G28: root-preserving contractions with actual phase derivatives

Frozen scope: [root-preserving-cover](routes/root-preserving-cover.md).
Derive exact secants from real derivatives, validate rational image enclosures,
and integrate closed contractions and splitting without assuming root uniqueness.
Every numerical residual/Jacobian bound and whole-root certificate remains an
explicit proof obligation until actually verified; this is not the parent endpoint.
