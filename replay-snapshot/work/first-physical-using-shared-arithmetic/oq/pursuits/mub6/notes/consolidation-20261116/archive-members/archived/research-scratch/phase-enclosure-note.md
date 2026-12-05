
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
Next instantiate exact finite polynomial evaluation (or a new data predicate)
and connect phase-box membership/normalized vector transport. The candidate
root existence, uniqueness and complete phase coverage remain separate duties.
