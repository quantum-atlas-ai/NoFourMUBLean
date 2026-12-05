# S4-OPEN-MUB6：冻结研究合同

- Stable question name: `mub6`; GOALS unit: `S4-OPEN-MUB6`.
- Parent card: [S4-OPEN-MUB6](../../questions/mub6.md).
- Output class: independent verification and formalization, not a first-solution claim.
- Current mathematical snapshot: [proof-plan](proof-plan.md).
- Source ownership and persistent consumers: [MUB6 Lean](../../QatlibOpenQuestions/OpenQuestions/MUB6/README.md).

The original universal endpoint and the mathematical G contracts below remain unchanged.
Public theorem namespaces/FQNs are preserved. File relocations do not weaken their types.
The six-dimensional model, reductions and independent certificate bridges live under
`Qatlib/OpenQuestions/MUB6/`; generic interfaces remain in Foundations and
source-bound canonical results remain in the 2012 Paper. Strict consumers live in
`verification/Tests/`. Scientific source identities and registration gaps are in
[sources](sources/README.md), not duplicated metadata.
Branch/head, authorship, actual checks and old failures belong only to
[PR603](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/603).
The frozen originals and version relationships remain available in that PR's Git history;
this document records their current mathematical contracts, not a chronological run log.

## Contract provenance and numbering

The contracts below comprise `603:G1` through `603:G30` and the later
`603:G32`–`603:G34` signed-seed contracts. G31 is a separate QSP preliminary
study, not a MUB contract. The imported seed/Stage A contracts use `631:G1` through `631:G59` and are
preserved separately in [PR631 contracts](contracts/pr631.md). Equal numbers
do not identify equal propositions. Both original histories and discussions remain
accessible in [PR603](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/603) and
[PR631](https://github.com/TMYTiMidlY/qatlas-lean-lib/pull/631). The combined plan
uses GOALS unit IDs, not a renumbered or weakened parent endpoint.

## Unchanged parent endpoint

Exclude arbitrary four orthonormal bases in C^6 with squared overlaps 1/6 for every
pair of distinct bases and every pair of columns. Combine with an exact three-basis
construction to obtain N(6)=3. No Fourier-family or finite-phase restriction, float
tolerance, or assumed certificate replaces this endpoint. The parent is not proved;
no axiom or placeholder for its conclusion is introduced.

## Unit routing and integrated model contracts

The original 603 G contracts below remain in their own numbering domain. The
planning graph uses complete work units: model/existence bridges and lossless
reductions map to `S4-MUB6-MODELS` / `S4-MUB6-ALGEBRAIC132`; fixed T0, cylinders
and Sun source geometry map to `S4-MUB6-LOCAL`; the original same-source two-six
consumer maps to `S4-MUB6-STAGE-C`, with real full execution obligations in
`S4-MUB6-GLOBAL-CERTIFICATE`. A partial reference is not unit completion.

The integrated model contract uses existing column-unitary and ONB-coordinate
interfaces, without reconstructing the source's three bases. Its authoritative
complete types are in [BasisColumnsBridge](../../QatlibOpenQuestions/OpenQuestions/MUB6/BasisColumnsBridge.lean),
with explicit strict bindings and the actual three-basis consumer in
[MUB6BasisColumnsBridgeRegression](https://git.chenzhaoyun.com/qatlas-lean-org/qatlas-lean-lib/src/branch/main/docs/dev-doc/lean-validation.md):

- `basis_from_columns_inner` and `columns_from_basis_inner` preserve the exact
  complex inner product for all six columns and both directions.
- `mub_family_exists_iff_complete_bases n` relates unrestricted QState `IsFamily`
  existence to actual complete `BasisMUBFamily` existence for every family size n.
- `four_bases_exist_iff_complete_bases` binds the original `FourBasesExist` endpoint.
- `three_complete_bases_exist` directly reuses `MUBProduct.threeBasesExist` to give
  unconditional three complete ONBs; it is the known lower bound, not an upper bound.

No family/phase restriction, approximate tolerance or upper-bound premise is
introduced. The original signatures, standard axiom whitelist and actual
consumers remain mandatory; current validation evidence belongs to PR603.

## Initial helper contracts (not a reduced parent endpoint)

G1: For all d,k, all families of d columns in C^d, and every unitary U, applying U
to every column preserves and reflects all orthonormality and pairwise squared-overlap
constraints. Reuse Qatlib.Inner and ApplyGate; no new inner-product model.
G2: For z:C, a,b:R, |Re z|<=a and |Im z|<=b imply normSq(z)<=a^2+b^2.
G3: An exact rational checker accepting a^2+b^2<1/6 excludes normSq(z)=1/6 for
all z in the corresponding closed centered box. No float or native_decide.
Validation: real module builds, strict regression consumers and axiom inspection.
Residual: global coverage, actual certificates, arithmetic and final-basis bridges.

## Lean bindings and reproducible helper validation

G1: Qatlib.MUB.isFamily_applyCommonUnitary_iff in
Qatlib/Foundations/Core/MutuallyUnbiased.lean.
The signature quantifies over arbitrary d,k,U,B and requires U in Matrix.unitaryGroup.
The IsFamily predicate includes orthonormal columns and every distinct pair, not one pair.
G2: Qatlib.ComplexBox.normSq_le_of_abs_le in
Qatlib/Foundations/Polynomial/ComplexBoxExclusion.lean.
G3: Qatlib.ComplexBox.rejectsUnbiased6_sound in
Qatlib/OpenQuestions/MUB6/MUB6BoxExclusion.lean.
Its only geometric premises are the two actual component bounds; checker acceptance
is a rational inequality, not an assumption of the desired MUB nonexistence result.
Consumer: verification/Tests/MUB6PursueRegression.lean; Tests warnings are errors.


## Additional helper contracts

G4: The matrix whose columns are an arbitrary d-column orthonormal family is
unitary. Qatlib.MUB.columnMatrix_mem_unitary; its action on each Ket
recovers that column (applyGate_columnMatrix_ket).

G5: For arbitrary k,d and any r : Fin k, a common unitary sends B r to Ket and
preserves IsFamily. Qatlib.MUB.normalize_selected_basis. In C^6, this
gives an exact equivalence between FourBasesExist and existence of a family with
B 0 = Ket: Qatlib.MUB.fourBasesExist_iff_firstKet.
No inverse implication requires an external existence assumption beyond its own
right-hand witness. These are reduction lemmas, not the no-four-MUB theorem.
Strict consumer examples and axiom reports: verification/Tests/MUB6PursueRegression.lean.

## G6: translated rational closed-box exclusion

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

## G7: translated exterior and combined rational exclusion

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

## G8: computational-coordinate bridge to box exclusion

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

## G9: Three-unitary necessary condition

For four complex MUBs in dimension six with first basis Ket, the
remaining column matrices U, V, W are unitary and satisfy six overlap
conditions: all entries of U, V, W, UᴴV, UᴴW, VᴴW have normSq = 1/6.
An unrestricted four-basis witness implies existence of such a triple
via the earlier lossless first-basis normalization.
Lean bindings: MUB.columnMatrix_conjTranspose_mul_apply,
MUB.IsUnbiasedTriple, MUB.unbiasedTriple_of_firstKet,
MUB.fourBasesExist_imp_unbiasedTriple.
This proves the necessary direction only, not an equivalence.
This G9 contract is only the necessary direction; the converse is fixed separately
in G10. Global exclusion remains a separate obligation.

## G10: exact converse and equivalence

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
Persistent strict consumers must bind the complete type and retain the axiom whitelist.
This is an equivalence, NOT nonexistence of any such triple.

Source availability and helper proofs do not constitute original-endpoint acceptance.
Paper registration, complete type/axiom checks and full-project validation are separate obligations.

## G11: exhaustive rational split-certificate kernel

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
strict consumer: verification/Tests/MUB6CoverCertificateRegression.lean.
Required tests: successful local split, missing child, invalid cut, ambiguous
root, boundary coverage, root embedding and conditional original-mission consumer.
Existing source and Tests remain unchanged. Original execution, stronger polynomial
leaf rules and an actually accepted global certificate remain explicit obligations.

## G12: certify the limitation of the entry-only rule

Before extending the search, prove that NO finite split certificate using only
rejectEntry can accept the full root. Exhibit an exact point with every complex
entry equal to sqrt(1/6), which lies in the root and satisfies every entry-norm
constraint; it is not a unitary/MUB witness. Tree coverage forces some leaf to
retain this point, so the entry-only checker cannot reject every leaf.
This is an algorithmic limitation, NOT a counterexample to the MUB endpoint.
Path: Qatlib/OpenQuestions/MUB6/MUB6EntryOnlyLimitation.lean. Strict tests must
consume the quantified no-acceptance theorem, not only a few shallow trees.

## G13: joint-box real column-orthogonality exclusion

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

## G14: bilateral real/imaginary column-overlap leaf checks

For arbitrary closed 216-coordinate rational boxes, prove an exact rational
UPPER enclosure of every product of two real coordinate variables.
Combine product lower/upper endpoints to enclose BOTH real and imaginary
parts of the six-row Hermitian overlap of any distinct columns in any of
U,V,W. Treat every closed face inclusively; only strict separation from
zero may allow rejection. Verify both lower-positive and upper-negative
branches for each component; the rejected diagonal i=j must remain false.
Use the actual conjugate-linear Qatlib.Inner convention, not a
floating-point surrogate. Extend the G13 leaf vocabulary while retaining
its entry-norm checks, with a sound conditional G11 full-root certificate
consumer. Include strict regression consumers for a box of uniformly
negative real column overlaps, a positive imaginary overlap, and a
conservative root rejection case. These are LOCAL certificates, not a
complete global exclusion. The source under development is
Qatlib/OpenQuestions/MUB6/MUB6ColumnBilateral.lean, with consumer
verification/Tests/MUB6ColumnBilateralRegression.lean. G11-G13 remain unchanged.

## G15: exact relative-unitary overlap intervals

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

## G16: lossless phase gauge for arbitrary MUB families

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
Strict consumer: verification/Tests/MUB6GaugeRegression.lean. Preserve all previous
research files, including inherited G15, without claiming them as new work.

## G17: radical-free dephased Hadamard triple formulation

Scale normalized matrices by 1/sqrt(1/6). Prove the resulting full existence
problem is equivalent to three arbitrary complex matrices H,K,L with
Aᴴ A = 6 I for each A, normSq of every entry equal to 1, and normSq of
every entry of HᴴK,HᴴL,KᴴL equal to 6. First rows of all three and the
first column of H are exactly 1. The resulting constraints contain integer
coefficients only; the square root is confined to the proved equivalence map.
Do not assert feasibility or infeasibility. Test the normalization constants
(especially relative-overlap squared factor 1/36) and both directions.
Reusable module: Qatlib/OpenQuestions/MUB6/ComplexHadamardTriple.lean.
This connects G16 to an exact polynomial-search domain rather than counting
more leaf checks as evidence of global progress. Source: seed:extendibility,
with the three-matrix normalized contract already established in this branch.

## G18: exact linear elimination to 132 real coordinates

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

Code: Qatlib/OpenQuestions/MUB6/ComplexHadamardLinear.lean, with strict consumer
verification/Tests/MUB6LinearRegression.lean. Require direct Lean build, local
unified audit, axiom whitelist and provenance logging. Full-project
integration and an accepting global certificate remain separate goals.

## G19: lossless 132-real closed-cover kernel and affine last-column leaf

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

Code: Qatlib/OpenQuestions/MUB6/MUB6ReducedCover.lean.
Strict consumer: verification/Tests/MUB6ReducedCoverRegression.lean.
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
Section 6.2. Code: Qatlib/Papers/OnTheImpossibilityToExtendTriplesOfMutuallyUnbiasedProductBasesInDimensionSix2012/CanonicalProductBases.lean; strict consumer required.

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

Paired statement: `Qatlib.Papers.McNultyWeigert2012.CanonicalUnextendibilityRestricted`.
Answer: `Qatlib.Papers.McNultyWeigert2012.canonicalUnextendibilityRestricted`.
Both live under `Papers/OnTheImpossibilityToExtendTriplesOfMutuallyUnbiasedProductBasesInDimensionSix2012/`.
The final statement quantifies over every `ψ : QState (Fin 6)` and rejects all
18 simultaneous exact overlap equations with `MUBProduct.bases`.
From the Ket equations derive normSq(ψ_i)=1/6; setting c=6*conj(ψ_0)
gives normSq(c)=6, z_i=c*ψ_i, z_0=1 and normSq(z_i)=1.
`no_flat_extension` supplies the actual Hermitian-overlap inputs to the checked
finite identity `MUBCanonicalCertificate.no_solution`; no external proof flag,
finite grid, product-state premise, or unproved certificate is part of the answer.
Strict consumer: `verification/Tests/MUB6CanonicalRegression.lean`, including a full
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
verification/Tests/MUB6QuantitativeRegression.lean. Candidate generators/failed trials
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

## G24: reconstructed H boundary and corner circles

For every complete ReducedHadamardSystem132 P Y Z, the four non-corner H row
endpoints and four column endpoints are -1 minus their retained four-term sums;
the ninth corner is 3 plus the sum of all16 retained complex P entries.
All nine have squared modulus exactly1. Prove two-sided closed rational
unit-circle enclosures, accepting only strict inside/outside separation.
The row/column orientation, all16 corner dependencies, old K/L rules and every
boundary are retained. A checkerboard of exact ±1 entries witnesses that the
corner rule can reject while all eight other H boundaries stay on the circle;
this is a local-rule regression, not a MUB witness or a global certificate.
Code: MUB6ReducedRadialExclusion, MUB6ReducedHBoundary, MUB6ReducedHCorner;
consumers: the corresponding three verification/Tests regressions.

## G29: source-bound Stage C and execution-evidence inspection

The complete geometric contract is [global-proof-first](routes/global-proof-first.md).
Derive twelve distinct labels from actual two-basis constraints, retaining a shared
source/displacement, two disjoint orthogonal six-cliques and all36 unbiased cross edges.
No FourBasesExist conclusion is delivered without actual full candidate coverage,
edge soundness and no TwoSixPattern. The source wire-format auditor proves no geometry
or binary64 semantics; every cap/failure remains unresolved until genuine fallback evidence.
Its preflight keeps all11 original required paths including proof_run.py.

## G30: selected original scalar obligations

MUB6OriginalScalarAudit binds actual Real.pi and the fixed source's rational literal,
the signed resolvent-addition surplus and explicit scalar comparisons. It is not an
implementation of binary64 instructions, compiler lowering or the full source theorem.
Historical consumer: `verification/Tests/MUB6OriginalScalarAudit.lean`.
The restored current consumer is
[MUB6OriginalScalarAuditRegression](../../verification/QatlibOpenQuestionsTests/MUB6OriginalScalarAuditRegression.lean);
its source and validation are recorded in the
[scalar-audit consolidation note](notes/consolidation-scalar-audit-20261116.md).

G31 C02 materials are a separate preliminary topic, not a new MUB contract or an
accepted reduction of this parent endpoint; see [QSP Newton](../qsp-newton/README.md).

## 603:G32: actual signed-seed Stage A batch filtering

Unit: `S4-MUB6-STAGE-A`. The parent arbitrary-four-basis endpoint is unchanged.
The specific signed seed is `a=-1,b=c=(1,1,-1,-1)`; this is not a restriction
silently imposed on the parent. All other seeds and the surviving bins remain.

Canonical frozen public types and proofs are in
`Qatlib/OpenQuestions/MUB6/SignedSeedFrames.lean`,
`SignedSeedSlabs.lean`, `SignedSeedCellCover.lean`, and `SignedSeedSourceCover.lean`.
Namespace: `Qatlib.OpenQuestions.MUB6.SignedSeed`.
`actual_source_covered_by_surviving_cells` takes actual six-by-six complex H,
all entry norm squares 1, both Gram equations, one real nine-phase displacement
of squared norm at most `(1/32)^2`, and the exact E/B/C phase-match equations.
It derives `ja:Fin128,jt:Fin64,jb jc:Fin256`, `24≤jt≤39`, and Frobenius
comparison error `<1/8`. No inverse, polar witness, chosen midpoint or distance
bound is assumed. `rejected_cell_has_no_flat_completion` proves rejection for
all 48 rejected mixing bins and arbitrary other three angles, not just centers
without an error neighborhood. The norm/phase conventions match the fused G53.

The strict regression `verification/Tests/MUB6SignedSeedCellRegression.lean`
checks the executable 48-index set, its adjacent surviving endpoints, exact
finite grid sizes and a closed angular boundary consumer. Source-specific
nonzero-displacement regression is separate from any global claim.
Full formulas, proof and remaining obligations: [signed-seed-cells](routes/signed-seed-cells.md).
This is a local screening-and-cover result, not full seed exclusion, an accepted
whole-domain certificate, a measured runtime improvement or established novelty.

## 603:G33 — signed seed 的完整残差、八中心舍入及真实 source 覆盖

冻结输入基线：`315dfc64b570d651b1096924f59a25566c87bec0`。本子目标属于
`S4-MUB6-STAGE-A` 的实际局部补全/覆盖，不改变任意四基排除的父合同。
源码归属 OpenQuestions；没有新增 Foundations/Papers/metadata coverage。

写入范围：`Qatlib/OpenQuestions/MUB6/{SignedSeedFlatEnergy,SignedSeedFiniteCenters,SignedSeedFiniteSourceCover}.lean`、
MUB6聚合、`verification/Tests/MUB6SignedSeedFiniteRegression.lean`、本合同、proof-plan、
`routes/signed-seed-finite-centers.md`。不得改既有G32证明、依赖pins或严格Tests设置。

命名空间统一为 `Qatlib.OpenQuestions.MUB6.SignedSeed`；完整binder以公开
定理类型及严格消费者为冻结对象，不复制另一个可漂移的Statement。

- `comparison_energy_identity`：任意复U，实际D(U)平坦残差=四entry模方偏差/实部的非负平方和。
- `flatEnergy_bound`：任意flat A、‖A−D‖F≤z，给E(D)≤(2+z)²z²；不假设D本身flat。
- `near_unitary_vertices`：U实际酉、上述距离且(2+z)z<1，存在同一符号矩阵S，
  **推出**S酉及‖U−S‖F≤(2+z)z。不能把S可逆或酉预置为输入。
- `eight_signs`/`exact_flat_comparison_iff`：有限8标签计数；精确flat unitary comparison
  等价于落在这些符号中心，不是先限制原问题为离散相位。
- `actual_source_covered_by_eight_centers`：保留G32实际H的所有单位模/双Gram、
  九相位闭能量球与同一seed匹配；构造b满足goodSigns及酉性，真实D到D(vertex b)
  的距离≤(8+17√6)/64。不输入polar、框架逆、网格中心或最终误差。

严格消费者核八标签、奇异符号排除、exact双向类型、实际酉反例对旧mixing必要条件的
区分，并复用既有theta=1/64的真正非零源（不是单纯给零位移一个正预算）。
验收入口为相关Lake目标与同版本verification.check；后者若前门失败应分别登记。

父残余：此为一个source球的保守有限覆盖，八球未排除，其他seed未覆盖；缺原全局
Jacobian/中心算术、B细化/C同源联合排除与全域证书。新颖性与成本优势均须独立确认。

## 603:G34: grid-free signed-seed polar comparison and eight-center localization

Unit: `S4-MUB6-STAGE-A`; the parent arbitrary-four-basis endpoint is unchanged.
The certified source is the same genuine signed center and closed nine-phase
ball of G32/G33. Public source FQNs in namespace
`Qatlib.OpenQuestions.MUB6.SignedSeed`:
`grid_free_polar_square` and `grid_free_polar_close` derive a real polar V
and strict lower-block Frobenius comparison <1/16 without an angle midpoint;
`sharp_scalar_rounding` derives a factor-five per-entry rounding inequality
only when its actual residual is <=1/8;
`actual_source_grid_free_eight_centers` uses the same actual H, polar and
finite signs to get a genuine flat D block within strict distance 1/4
of one of the eight unitary comparison centers. No hand-supplied
polar/certificate, false finite-phase restriction or excluded true H is used.
Strict consumer: `verification/Tests/MUB6SignedSeedGridFreeRegression.lean`,
including the proven nonzero-phase Hadamard from G32.
All other seed neighborhoods, full-H phase radius/Stage C certification,
and two-extra-bases compatibility remain open. A tighter local upper bound
than G33 alone does not establish novelty or an advantage over OpenAI.
Mathematics and constants: [grid-free route](routes/signed-seed-grid-free.md).
