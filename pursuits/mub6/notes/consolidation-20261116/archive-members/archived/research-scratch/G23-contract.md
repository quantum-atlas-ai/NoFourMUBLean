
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
