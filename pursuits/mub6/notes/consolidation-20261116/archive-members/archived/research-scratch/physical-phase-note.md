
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
