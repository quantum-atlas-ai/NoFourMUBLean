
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
