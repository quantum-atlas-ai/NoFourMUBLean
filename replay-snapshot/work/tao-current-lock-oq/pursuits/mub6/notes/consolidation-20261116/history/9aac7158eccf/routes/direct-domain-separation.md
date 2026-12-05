# G27: exact polynomial separation of complete A119 angle domains

The parent remains arbitrary four complex MUBs in dimension six. This route
removes the old assumed overlap-enclosure premise for the specified 48 small
angle domains, not the separate source-candidate coverage obligation.
All finite evaluation and search-domain machinery belongs to QuantumAlgorithm/OpenQuestions/MUB6.

## Exact arithmetic and continuous semantics

Use rational pairs with componentwise addition and complex multiplication.
Prove that casting their finite power series into Complex equals
P32(x)=sum_(m<33)(i*x)^m/m!. The existing analytic theorem bounds the true
phase error by 10^-8 on [-7,7], independently of machine trigonometric code.
The actual source-run small-domain centers are integer vectors over Q=2^44;
every radius is 17592186045/Q. The root-file identity is recorded beside data.
This data does not assert that a root exists or exhausts all physical candidates.

The pair test computes q=1+sum_(j<5) P32(center_bj-center_aj) exactly.
It accepts if either absolute component exceeds
10*smallRadius + 5/10^8 + 1/20. `cast_overlap` identifies that calculation
with the analytic polynomial. Closed domain membership and `pair_enclosure`
then imply actual raw overlap norm >1/20, normalized overlap norm >1/120.
No old C++ interval or `EnclosesOverlaps` is assumed in this implication.

## Complete finite checks and repeated-domain issue

Check every a<=b among the 48 labels, allowing only the previously checked
compatibility-graph edges as unexcluded pairs. Include a=b explicitly.
This permits selecting different phase vectors from the SAME small domain:
root uniqueness is unnecessary for the geometric no-basis conclusion.

A six-position graph is the pullback of the certified triangle-free label graph.
Every missing position edge has the strict overlap gap, including repeats.
The already proved graph-to-Gram argument gives defect >1/1200 for any six
normalized domain vectors with arbitrary independent unit global phases.
This is a geometric statement about ALL vectors in the boxes, not just
presumed roots or a finite list of exact selected representatives.

## Remaining obligations and validation

Finite pair acceptance is verified by kernel reduction, never native_decide.
Generated batch proofs are only a resource organization; each explicit row
must be checked and their conjunction consumed without gaps. A failed row
cannot be dropped, and closed boundaries remain included.

To infer a source-Hadamard no-third theorem, still prove that all actual
common unbiased candidates admit phase representatives in the union of these
domains. Complete native exhaustion is separate evidence; its analytic
root-preservation/coverage interpretation is not supplied by a PASS string.
The original unrestricted four-basis problem outside this source neighborhood
is not resolved. No priority claim is made for polynomial bounds or graph theory.

## G27 certified finite rows and large-domain endpoint

All48 rows, including a=b, have kernel-reduced proofs of RowPass, combined
by an explicit Fin48 elimination. These cover 1092 distinct-label nonedges
and48 equal-label cases;36 graph edges are deliberately not excluded.
There is no externally assumed finite acceptance flag in the final theorem.

The large domains actually used by the source's coverage leaves share the
same48 centers and have radius70368744178/Q. The exact inequality
10*r_large+5/10^8+1/50 <= 10*r_small+5/10^8+1/20
lets the SAME center certificate prove raw overlap>1/50 throughout every
nonedge pair of large closed domains. Normalization gives >1/300.

`MUB6DirectDomainEndpoint` allows independent theta_j in the domain with
label_j, including different angles for repeated labels, and arbitrary unit
column phases. It proves small-domain six-column Gram defect>1/1200 and
large-domain defect>1/7500. Moreover, `no_three_in_large_domains` excludes
three pairwise orthogonal vectors anywhere in the union of the48 large
domains. This is a full continuous-domain geometry result, not just a theorem
about chosen centers or presumed unique roots.

`no_basis_of_large_domain_cover` therefore needs only the visible remaining
candidate-to-large-domain COVERAGE premise. It does not require existence
of a root in each domain, uniqueness, a precise48-ray count, or the old
`EnclosesOverlaps`. Complete native exhaustion has been reproduced, but its
root-preserving continuous interpretation still needs formal verification.
No unrestricted source-Hadamard neighborhood or N(6)=3 upper bound is claimed.

## G27 physical input and the remaining coverage theorem

For every actual complex vector with each squared coordinate modulus1/6,
`flat_vector_phase_representation` constructs a unit global phase c and
five real angles in the FULL closed cube[-pi,pi]^5, such that
psi_i=c*unitVector(theta)_i. Nonzero normalization is derived from the
positive sixthAmplitude, not assumed, and the first normalized coordinate
is made exactly1 before applying Complex.arg. The seam endpoints are retained.

`common_candidate_phase_solution` proves exact equivalence in the necessary
direction between physical normalized overlaps1/6 and the unnormalized
phase-vector equations normSq(Inner(H_column,phaseVector(theta)))=6.
The two normalization factors contribute1/36; the free unit phase contributes1.
No phase discretization or product-state assumption enters this step.

`no_candidate_basis_of_phase_cover` and `no_four_with_source_of_phase_cover`
then bind the actually proved domain geometry back to the original IsFamily
model. The sole source-specific assumption is explicit: ALL solutions of the
actual phase equations in[-pi,pi]^5 must lie in the certified large-domain
union. This remains to be formally proved, not defined to hold or made an axiom.
It concerns a particular source H. No such coverage is asserted for all
Hadamards: sources supporting a third basis cannot satisfy this no-third cover.
The unrestricted four-basis endpoint still needs other source regions as well.
