
## G28 concrete polynomial validator: removing a numerical-Bounds oracle

For |H_ij|<=1 and |H_ij-A_ij|<=eta, with exact rational complex A,
let ep=eta+(1+eta)*10^-8 and ew=6eta+5(1+eta)*10^-8.
For |m_k|<=7, direct rational complex P32 evaluation gives the approximate
wave and derivative column with respective errors ew and ep. Therefore
F center error is bounded by ew*(12+ew); J center error is bounded by
2*(ew+(6+ew)*ep). These inequalities concern the actual Hermitian residual,
not an unrelated polynomial system or supplied numerical Jacobian.

For |theta_k-m_k|<=r_k, the actual Jacobian varies by at most
2*sum_i r_i+12*r_k in column k. Combining the point error and this budget
constructs an executable rational Witness containing full-box F/J bounds.
`polynomialWitness_bounds` proves it; `polynomialBoundsCheck_sound` validates
actual proposed data by exact equalities and domain checks. Source uncertainty
is uniform, so the same validator covers all H in a certified entrywise ball.

`no_four_of_polynomial_cover` composes the numerical validator, mean-value
zero containment, closed-tree coverage, large-domain geometry and original
IsFamily. It has no derivative, Jacobian-Bounds or generic-validator premise.
The remaining inputs are the proved static enclosure of the true source H
and an actual accepted finite whole-root tree. No such source tree is yet given.

The regression verifies a concrete nonlinear phase residual with rational
all-ones coefficients on[-1/100,1/100]^5, an actual generated Witness and a
contraction-to-empty certificate. This is an arithmetic/semantics test, not
a Hadamard/MUB construction. Forged zero residual error, negative eta and
out-of-range centers are rejected. Original quartet types remain unchanged.
