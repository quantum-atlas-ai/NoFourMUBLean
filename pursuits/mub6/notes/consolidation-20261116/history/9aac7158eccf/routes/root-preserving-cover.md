# G28: checked root-preserving contractions for phase coverage

The endpoint is still arbitrary four MUBs in C^6. This route supplies the
missing semantic contraction step, not a completed full-source cover.
Problem-specific algorithms and conditional interfaces belong to QuantumAlgorithm/OpenQuestions/MUB6.

## Mean-value and exact rational enclosure

For a differentiable map F:R^n->R^n and a closed rational box b, apply the
one-dimensional mean value theorem along m+t(x-m), separately to each row.
This yields A with F(x)-F(m)=A(x-m); each row is evaluated at a possibly
different point, but all entries stay within the same uniform Jacobian box.
For F(x)=0 and ANY matrix M,
x = m - M F(m) + (I-MA)(x-m).
No inverse, determinant, contraction constant or unique-root hypothesis is used.

Exact rational data fc,fr,C,D bound F(m) and J(y) componentwise.
E_ij=|(I-MC)_ij|+sum_k |M_ik| D_kj.
The image is centered at m-M fc with radius
sum_k |M_ik| fr_k + sum_j E_ij radius(b)_j.
`image_contains_zero` proves that every actual zero in b is in this image,
including zero-width and boundary cases. Negative uncertainty is invalid.
The finite witness is not a certificate of its own analytic correctness:
`Bounds F J b w` must come from proved numerical evaluation rules.

## Actual phase residual and derivative

wave_j(theta)=Inner(H_column_j,phaseVector(theta)).
F_j=normSq(wave_j)-6 for the first five source columns.
Each full PhaseSolution satisfies F=0; the reverse is not needed or asserted.
The derivative column is b_jk=conj(H_(k+1,j))*i*exp(i theta_k).
J_jk=2*(Re(wave_j)*Re(b_jk)+Im(wave_j)*Im(b_jk)).
`residual_along_derivative` differentiates the actual Hermitian expression,
not an independent formal Jacobian array supplied by a generator.
The squared-overlap formula is valid for any complex H, before imposing flatness.

## Tests and remaining obligations

The regression instantiates a nonlinear x^2-2 map on [1,2], whose exact
image is [5/4,19/12], proves its derivative and interval bounds, and proves
that every original root remains in the smaller box. M=0 is verified to
retain the entire parent, and negative derivative radius is rejected.
A source consumer uses the actual phase derivative and PhaseSolution.

Next combine image intersection with closed binary splitting, rejecting
unresolved branches and unverified derivative/residual data. Certify actual
source interval bounds and execute the whole candidate cover; no old C++
node count is inherited by a replacement operator. Shrinking a box alone
is neither a root-existence theorem nor a proof that all candidates were covered.

## G28 finite root-cover tree and original-vector consumer

The tree admits unresolved, empty, destination, binary split and contraction
nodes. Empty means a strict reversed endpoint, not a singleton. A destination
must contain the whole current box. A split needs its cut in the current
interval and BOTH subtrees. A contraction requires valid nonnegative data
AND an accepted bound checker with separately proved semantic soundness;
it continues on the exact intersection of b and its zero-preserving image.
`coverCheck_sound` proves every actual zero lies in a declared destination.
No branch counter, machine progress marker or discarded box supplies coverage.

The physical consumer uses the dyadic root[-q,q]^5 with
q=55267482437723/17592186044416, proven to contain the entire closed
principal phase cube[-pi,pi]^5, and the actual48 G27 large destination
domains. `no_four_of_checked_phase_cover` connects accepted trees to original
IsFamily, with precise bound-checker soundness and actual acceptance premises.
No full-source tree or universal-H bounds validator is asserted to exist.

A fully instantiated nonlinear x^2-2 example validates the bound data and
accepts a contraction to[5/4,19/12]. Regression rejects a premature destination,
M=0 used to force contraction, a false bound checker, a missing child and an
out-of-range cut; tests both sides of the shared splitting face and refuses
to classify a point interval as empty. This is an end-to-end test of the
actual contraction/split interpreter, not a source-MUB full-cover certificate.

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
