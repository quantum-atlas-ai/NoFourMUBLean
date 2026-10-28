# Lossless gauge fixing and the exact polynomial endpoint

## Endpoint and proof status

The endpoint is still NOT FourBasesExist, followed by an exact three-basis
construction for the maximum-number statement. Nonexistence is not proved here;
the exact three-basis construction is available in the 2012 Paper.
The reductions below are kernel-checked prerequisites, not an infeasibility result.
All definitions and proofs are in Foundations/Core/MutuallyUnbiasedGauge.lean
and QuantumAlgorithm/OpenQuestions/MUB6/ComplexHadamardTriple.lean; no Lean file imports TASK.

## Why change the route

A tree checker being sound does not produce an accepting full-domain tree.
Entry-only subdivision was proved unable to close the root. The inherited
G13-G15 rules now include column orthogonality and cross-matrix overlaps,
but subdivision of all 216 raw coordinates still retains gauge redundancy.
Eliminate that redundancy exactly before proposing further global searches.

## Exact gauge argument (proved)

Let q=sqrt(1/6)>0. First normalize the computational basis by the existing
common-unitary iff. Multiply each vector in each other basis by conj(z)/q,
where z is its first coordinate. Exact normSq(z)=q^2 proves this is a unit
phase and sends z to q. Apply the SAME coordinate phase to every basis
to make the first vector of the selected nonstandard basis constant q.
Its first coordinate phase is 1. Restore the computational basis with
its inverse column phases. All three first rows and one first column
are now constant q. The argument never divides by an uncontrolled entry.
FQNs: normalize_phase_gauge, fourBasesExist_iff_dephasedTriple.

## Radical-free equations and reconstruction (proved)

Write U=qH, V=qK, W=qL. Then A^*A=6I for A=H,K,L;
each entry has normSq=1, and each entry of H^*K,H^*L,K^*L has
normSq=6. The crucial factors are q^2=1/6 for a single entry,
and q^4=1/36 for a relative overlap. No square root is in these equations.
All first rows and the first column of H are 1. Extract X of size 5x5
and Y,Z of size 5x6; the missing entries are fixed ones.
The extraction and reconstruction are exact two-sided existence reductions.
The 25+30+30 complex slots give 170 real coordinates, NOT a claim about
the dimension or rank of the solution set. Each complex slot has normSq=1,
so the real search domain is contained in the rational cube [-1,1]^170.
FQNs: IsHadamardTriple, IsDephasedHadamardTriple, ReducedHadamardSystem,
fourBasesExist_iff_reducedHadamardSystem, reducedHadamardSystem_normSq.

## Exact linear elimination (G18: kernel-checked)

For dephased H, the full square Gram equation implies both AᴴA=6I and
AAᴴ=6I. Orthogonality with the all-ones row/column forces every
internal row and column of H to sum to -1. For K,L, their all-ones
first rows force every nonfirst full row to sum to zero. These 19
independent affine equations eliminate five H internal row endpoints,
ten K/L row endpoints and four additional H column endpoints.
The resulting H 4×4, K 5×5, L 5×5 free arrays contain 16+25+25=66
complex coordinate slots =132 real slots; the 19 omitted complex
entries are reconstructed by explicit finite sums. In particular the
H corner is forced consistently by row and column equations, not
independently sampled. The final complete Gram/unit-circle/cross-matrix
constraints are tested on the RECONSTRUCTED 6×6 matrices.

The unconditional theorem `fourBasesExist_iff_linear132` in
QuantumAlgorithm/OpenQuestions/MUB6/ComplexHadamardLinear.lean is a lossless equivalence,
verified with strict Tests. It does not show feasibility or infeasibility,
and 132 counts ambient real variables, not the solution manifold's
intrinsic dimension. No floating tolerances or division by candidate
entries, and no singular boundary strata are dropped.

## What would actually finish this route

Expand the exact Gram and squared-modulus equations into real polynomials f_i.
A checked identity -1 = sum_i a_i*f_i + sum_j s_j^2, or a corresponding
identity with sums-of-squares times nonnegative box constraints 1-x_l^2,
would refute every real solution. This is a certificate SHAPE, not an identity
we possess. No degree bound, practical generation cost or solver result is claimed.
An alternative is an actually accepted finite closed-box partition with the
existing sound coupled rules and additional exact polynomial propagation.
Numerical minimization, sampled failure and rejected leaves do not substitute
for either complete certificate. A polynomial expression compiler, exact
coefficient readback and connection to ReducedHadamardSystem are still needed.

## Source-specific route in parallel

Pinned source: openai/math@fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb,
preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/build/sections/.
Read seed.tex lines 1-215 (blob 1f6b00d164b73fb625ba9da201e0d7b6853d452d),
phase-cover.tex lines 1-180 (blob 1f8c3e232b5fb18b9b989ef2a17db0b51a4a6d1f),
and exclusion.tex lines 1-165 (blob 8b1b115f94fede86ca166b24a01b3780b28ff51e).
These are partial primary-source reads, not independent validation of the paper.
The paper covers second-Hadamard phase balls and five-phase candidate vectors,
then excludes two DISJOINT orthogonality six-cliques with all 36 cross edges.
All candidate vectors in a genuine witness share ONE Hadamard displacement.
Allowing independent displacements is only a relaxation, not a lossless
reconstruction: independently feasible candidates need not be jointly feasible.
Any stronger coupled exclusion must justify its use of the common displacement.
Approximate tangent directions retain certified normal error and singular cases.
The precise published preprint build subtree was fully listed, without code
or run archives there; this is not evidence of their absence elsewhere.
Authentic seven C++ sources, proof_run.py, all shards and fallbacks remain missing.

## Exact reduced-domain affine last-column constraints (G19)

After the G18 dephased row-sum elimination, each nonfirst K/L row is
represented by five retained complex numbers y_0,...,y_4 and one forced
number z=-Σ_j y_j. Crucially, the full Gram/unit-modulus predicate
imposes |z|²=1. Therefore both Σ_j Re(y_j) and Σ_j Im(y_j) are in [-1,1].
For any closed rational box on the 132 real coordinates, let L,U denote
the sums of its FIVE actual component endpoints. Every exact point in
the box satisfies L≤Σ_j component(y_j)≤U. Either L>1 or U<-1
contradicts the reconstructed unit-circle condition. This includes
every shared face: a threshold at exactly -1 or +1 is NOT excluded.

MUBReducedCover.rejectMissingLast implements four such strict tests
for K and L (real/imag, upper/lower), retaining the same source row
across all five entries. Its soundness theorem is kernel checked.
Positive test: for five K-row real entries in [1/2,1], L=5/2>1
while the five retained values individually need not fail modulus one.
This exploits forced affine coupling absent from purely entrywise rules.

The proved generic reduced-root bridge accepts a *real checked tree*
as an input. There is currently no accepting root certificate.
The H row/column and ninth-corner rules are preserved as G24. Full Gram/relative-product
propagation and a genuinely accepting whole-root certificate remain necessary.
