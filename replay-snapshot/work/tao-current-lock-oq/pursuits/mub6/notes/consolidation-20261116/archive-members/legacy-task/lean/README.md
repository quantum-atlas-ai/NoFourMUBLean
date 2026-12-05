# MUB6 branch-local Lean research

This directory travels with the pursue branch; it is not an admitted public
library and must not be imported by Foundations, Papers, or ci/Tests.
`MUB6Research/` preserves the exact six-dimensional model, lossless 132/216-real
reductions, proposed certificate-leaf algorithms and their strict regressions.
A proved reduction or leaf rule is not a completed whole-domain exclusion.
The original declarations and their quantifiers are retained after relocation.

Public, dimension-parameterized MUB definitions/gauges/compact stability remain
in Foundations/Core. Generic complex rectangle bounds and closed subdivision
soundness remain in Foundations/Polynomial. These modules contain no fixed T0
matrices, four-in-six endpoint, or 132-coordinate search implementation.

The fixed T0 construction, dimension-six normalization, actual finite algebraic
refutation, physical bridge and canonical neighborhood belong to the source-bound
2012 paper. They remain in Papers even while registry admission is pending.
The research reduction may import its normalization; the reverse is forbidden.

`../check_research.py` builds public dependencies and checks every research
module in dependency order with trust=0, autoImplicit=false and warningAsError=true.
Its private outputs are under the prescribed `~/.qatlas-lean-lib/tmp/` scratch;
no Lake library, pins or project validation standards are changed. All nine
relocated regressions are executed, not silently discarded from verification.
Prototype generators, failed experiments and logs remain in that scratch and
are not public source. Commands, exact tested revisions and outcomes are in PR603.
Formal library acceptance still uses the repository validation manual; this
explicit research check neither bypasses metadata nor claims whole-library approval.
