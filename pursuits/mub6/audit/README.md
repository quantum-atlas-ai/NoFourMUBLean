# Original global-execution evidence inspection

`openai_execution_audit.py` is a read-only, independent structural/provenance
auditor for the fixed OpenAI global MUB6 paper's execution.tex. It is NOT the
missing original runner, not a replacement native search, and not a Lean
certificate. The fixed execution.tex explicitly names
`verification/code/proof_run.py` at line 119; the required-file preflight retains
that original runner together with the seven C++ sources and extraction manifest.
No command here claims that N(6)=3 has been verified.

The original Record wire format is an eight-byte little-endian unsigned count,
then signed 32-bit k, 36 binary64 phases, k rows of 36 binary64 frame entries,
and C/n0/id/ort/hor/mnorm/froot/r, totaling 356+288k bytes per record. The streaming
reader rejects bad dimensions, cap excess, nonfinite or negative bound fields,
out-of-guard phases, truncated data, trailing bytes and changed input files.
A zero-count file is exactly eight bytes. It does not prove the stored Root
inequalities, orthogonality of the frame or the one-sided arithmetic model.

`check_batches` checks consecutive at-most-256 groups and completion-marker
counts against the exact fine records. Only the radius may change, to the
published binary64 .016, and it may not shrink the represented set. All other
bytes must match, including repeated records. `failure_subsequence` verifies
unchanged ordered failure records within their actual modulo-assigned inputs.

`check_c_run` requires the done count, exit and four failure categories to agree
with real parsed data. Every category is unresolved, including a graph-step cap.
`check_initial_chain` binds every initial C run to its batch before checking all
nonempty fallback files in C-locale filename order. `check_final_shards` requires
all four distinct modulo workers, full done coverage and no remaining failures.

The `CRun` dataclass is an explicit adapter interface, not a claimed original
status-file format. Parse the actual original status/log syntax only after that
material is acquired. Its values must be bound to real process records, sources,
argv, input identities and exit evidence; the dataclass alone certifies nothing.
The present APIs do not audit the seed file's distinct format, every A/B geometric
transition, compiler instructions or missing top-level orchestration.

`preflight` names missing mandatory original paths and returns exit 2. Even when
all paths exist, it reports only PATHS_PRESENT_ONLY and global_proof_verified=false;
it must not infer correctness from placeholder files or existence. The records
and subsequence commands similarly report only their exact structural scope.

Tests deliberately construct corrupt SYNTHETIC fixtures. They cover byte layout,
finite values, exact EOF, multiplicity/order, incorrect radii and marker counts,
missing successes or failures, lexical fallback order and final shard omissions.
They do not reproduce any original scientific run. Fixtures are retained under
the required QATLAS_MUB6_AUDIT_TMP scratch location; no system /tmp is used.
Run commands, tested SHA, failure outputs and local results belong to PR603.
General library validation remains in the repository's validation manual.

See [the source-first route](../routes/global-proof-first.md) for the global
mathematical obligations and for the separation from the Sun local computation.
