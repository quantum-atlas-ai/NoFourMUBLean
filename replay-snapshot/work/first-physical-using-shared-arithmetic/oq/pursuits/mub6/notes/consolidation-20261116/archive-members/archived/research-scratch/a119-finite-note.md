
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
