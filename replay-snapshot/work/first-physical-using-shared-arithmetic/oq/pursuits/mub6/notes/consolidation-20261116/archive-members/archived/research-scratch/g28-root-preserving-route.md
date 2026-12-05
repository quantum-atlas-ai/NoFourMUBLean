# G28: checked root-preserving contractions for phase coverage

The endpoint is still arbitrary four MUBs in C^6. This route supplies the
missing semantic contraction step, not a completed full-source cover.
All new algorithms and provisional interfaces remain in MUB6Research.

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
