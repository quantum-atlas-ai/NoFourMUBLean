# G26: certified common-ray graphs and the six-column Gram obstruction

## Unchanged endpoint and placement

The parent remains arbitrary four-MUB nonexistence in C^6 and the N(6)=3 endpoint.
This route audits a source-neighborhood obstruction, not every source matrix.
The source-bound finite graph/data bridge belongs to the Sun Paper directory.
Independent analytic replacements remain problem-specific research interfaces;
neither layer is a general-purpose Foundation or a complete paper theorem.

## Primary source and precise dependencies

Hao-Yu Sun, *Mutually unbiased bases: common states, completion, and extension
obstructions*, arXiv:2610.12180v1, Section 9.3 and Appendix D.
Official source: https://arxiv.org/src/2610.12180v1
The source claims 48 common unbiased rays on its exact-Hadamard source ball,
whose unnormalized entry radius is 10^-6 about its explicit H_star.
This is not the canonical T0 anchor and the two radii are not comparable.
The original code/input checks, complete native interval exhaustion, formal
finite-table validation, and continuous Lean interpretation are distinct stages.
Actual commands, run outcomes and input byte identities belong to PR603.

## Frozen mathematical bridge

For any triangle-free simple graph on six positions, Mantel's bound yields
at most nine undirected edges and hence at least twelve missing ordered pairs.
For six actual complex vectors B_i, define
D(B) = sum_(i,j) normSq(Inner(B_i,B_j) - delta_(i,j)).
If every distinct nonedge pair has squared overlap greater than mu>=0,
then D(B)>12*mu. In particular norm overlap>1/120 yields D(B)>1/1200.
An orthonormal family has D(B)=0, giving an actual vector-level obstruction.

The graph on positions is pulled back from ray labels. Labels need not be
injective: repeats yield overlap norm one by normalization, not a graph edge.
Each column may carry an arbitrary independent unit phase. Squared Hermitian
overlap is invariant under those phases, so the conclusion covers actual vectors.
This is the source's graph-to-gap argument, not a new extremal-graph theorem.

## Finite certificate and remaining semantic bridge

The A119 run provides 1128 integer endpoint records, one for every 0<=a<b<48,
and 36 possible edges. A key-list equality must check coverage and order, not
just compare lengths. An explicit two-color assignment verifies triangle-freeness.
Each nonedge record must prove a real or imaginary raw-overlap component has
strict distance greater than 1/20 from zero, with denominator Q=2^44.
The normalized overlap is the raw overlap divided by six, giving >1/120.
The prospective finite checker derives these inequalities from all recorded
endpoints, not from stored 'PASS', 'coordinate_gap', or 'complete' booleans.

The explicit missing Lean premise is that the root/candidate analysis puts
actual complex overlaps into those closed recorded rectangles. Native execution
and the written Krawczyk/Taylor proof supply separate evidence, not an axiom.
Likewise every common unbiased vector must be represented among the validated
ray domains up to unit phase; no finiteness or exhaustiveness is presumed.
Only after these analytic and coverage bridges are checked in Lean can the
source-neighborhood theorem be claimed as fully formalized. Original arbitrary
four-basis exclusion outside this reference neighborhood remains untouched.

## G26 finite-table implementation and physical endpoint

`MUB6A119Data` contains the actual 1128 raw integer rectangles and 36 possible
edges; they are explicit proof data, not trusted executable output. The source
pair ordering is reconstructed by `pairKeys`. `record_keys` proves exact list
equality, so every 0<=a<b<48 pair is represented, in order, without duplicate
or absent keys. `records_good` checks endpoint ordering and strict separation
of every nonedge; `edges_colored` validates an explicit bipartition of the graph.
All finite acceptance proofs use kernel reduction, never native_decide.

`RawPair.Contains` states closed real and imaginary bounds on the actual raw
complex overlap, scaled by Q=2^44. `raw_separated` derives norm>1/20, and
`enclosed_ordered_pair_gap` divides the actual overlap by six to get >1/120.
`enclosed_pair_gap` handles the reverse order by complex-inner-product symmetry.
`enclosed_rays_gram_gap` then consumes this real table and the proved
triangle-free graph, allowing repeated labels and arbitrary unit phases.
`no_orthonormal_candidates` explicitly consumes a complete candidate-to-ray
representation; that completeness is not hidden in a data file or a count.

These finite-table theorems do NOT assert `EnclosesOverlaps` for the source's
actual continuous roots. Proving that implication needs verified interval
trigonometry and the root-domain semantics, separately from the now-reproduced
native full exhaustion. No source-specific 48-ray existence or source-ball
no-third theorem is assumed as a Lean axiom. The conditional endpoint is a
precise remaining proof obligation, not a substitute for the parent theorem.

## G26 direct phase enclosure: avoiding a byte-for-byte trigonometric port

Let phase(x)=exp(i*x) and P32(x)=sum_(m<33) (i*x)^m/m!.
The fixed Mathlib `Complex.exp_bound'` gives, for |x|<=7,
|phase(x)-P32(x)| <= 2*7^33/33! <= 10^-8.
The actual phase map is globally 1-Lipschitz by the proved sine/exponential
norm bound; negative angles and closed boundary values are included.
For the genuine unnormalized phase vector v(theta)=(1,exp(i*theta_1),...),
the Hermitian convention gives Inner(v(alpha),v(beta))=
1+sum_j exp(i*(beta_j-alpha_j)), not the reverse sign.

If |alpha_j-a_j|<=r_j, |beta_j-b_j|<=s_j and |b_j-a_j|<=7,
`MUB6PhaseEnclosure.pair_enclosure` proves the closed complex-norm enclosure
|Inner(v(alpha),v(beta)) - (1+sum_j P32(b_j-a_j))|
<= sum_j(r_j+s_j) + 5/10^8.
This directly uses Mathlib's analytic exponential tail rather than assuming
that a machine Taylor routine has its desired semantics.

An exact-rational experiment on the actual 48 small root domains checks that
such a simpler enclosure can separate every one of the 1092 graph nonedges,
even with the looser 7^33/32! tail per phase. This is feasibility evidence,
not a Lean theorem about those specific finite polynomial evaluations.
The previously checked C++ rectangle table and these new enclosures are
DIFFERENT rectangles; do not claim `EnclosesOverlaps` for the former follows.
The direct finite polynomial/domain implication is supplied by G27; see
[direct-domain-separation](direct-domain-separation.md). It does not retroactively
validate these different C++ rectangles. Complete candidate coverage remains a
separate duty; root existence/uniqueness is unnecessary for the G27 no-basis route.
