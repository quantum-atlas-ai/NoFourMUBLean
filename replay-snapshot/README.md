# Replay source snapshot

This branch preserves source files, numerical inputs, generators and compact build receipts from the OQ MUB6 research workspaces at migration time. The hashes in [index.json](index.json) describe the included research files. Raw runtime logs and compiled artifacts are omitted.

- `work/` contains scratch Lake projects and source snapshots, including the six projects used by the repository's relocation script.
- `replay-scripts-and-receipts/` contains the scheduler-side research scripts and named results. Some scripts use the original host's paths.
- `other-work/` and `related-work/` contain additional source-only local versions.
- `uncommitted-oq/` contains relevant uncommitted changes from OQ worktrees.

Build statuses are continuation records. Candidate sources are accepted only after a kernel check and an axiom audit of the statement with its actual imports.
