# Documentation map

The reading path is:

1. [repository overview](../README.md) — scope and main theorem;
2. [`Verify.lean`](../Verify.lean) — the statement unfolded, and the axioms;
3. [blueprint](../BLUEPRINT.md) — the dependency graph of the proof;
4. [status and evidence ledger](BLUEPRINT_STATUS.md) — the Lean declarations
   of each node;
5. the linked Lean declaration and its imports.

## Reader references

| Document | Purpose |
|---|---|
| [PAPER_REVISIONS.md](PAPER_REVISIONS.md) | where the formal proof reads the paper differently, and why |
| [VERIFICATION.md](VERIFICATION.md) | what was checked about the main theorem, and how to reproduce it |
| [DESIGN.md](DESIGN.md) | scope, the statement, architecture, and trust policy |
| [BUILDING.md](BUILDING.md) | building with Lake, and how the checked objects were produced |
| [PAPER_VERSION.md](PAPER_VERSION.md) | the locked version of the paper and of the supplied proof texts |
| [NORMALIZATION.md](NORMALIZATION.md) | conventions: measures, factorials, scaling, norms |

## Status map

[BLUEPRINT.md](../BLUEPRINT.md) and [BLUEPRINT_STATUS.md](BLUEPRINT_STATUS.md)
were kept during the work and closed when Theorem 1 was proved. They record,
for every node of the paper's proof, what is proved, where, and in which
form. Their text keeps the working vocabulary of the project (the names of the
work lanes, commit identifiers, intermediate states), which a reader can
ignore: every node on the route to Theorem 1 is proved and merged.

## Development record

Everything else in this directory was written during the formalization and is
kept as a record. It is historical: it describes intermediate states, uses
the working vocabulary of the time, and is not updated. Where it disagrees
with the documents above or with the Lean sources, those prevail.

| Documents | Content |
|---|---|
| [PROGRESS.md](PROGRESS.md), [CC_HANDOFF.md](CC_HANDOFF.md) | chronological logs of the work up to 2026-09-28 |
| [STATEMENT_FREEZE.md](STATEMENT_FREEZE.md), [ASSUMPTIONS.md](ASSUMPTIONS.md) | statement reviews and the ledger of assumptions, as they stood during the work |
| [PAPER_TO_LEAN.md](PAPER_TO_LEAN.md), [PAPER_MAP.md](PAPER_MAP.md), [PAPER_NOTES.md](PAPER_NOTES.md) | the crosswalk, the source-node map and the correspondence notes of the earlier phases |
| [ROADMAP.md](ROADMAP.md) | the milestones |
| [ALEXANDER_BFK_FORMALIZATION.md](ALEXANDER_BFK_FORMALIZATION.md) and the `ALEXANDER_BFK_*` files | the formalization of Alexander's theorem and of the Burago–Ferleger–Kononenko bound, with build and audit receipts |
| `CHAPTER*_*.md`, `SECTION*_*.md`, `AUTHOR_*.md` | progress records by chapter, and the records of the corrections confirmed by the authors |
| `EXPLANATION_*_PROGRESS.md`, `ACTUAL_*.md`, `NATIVE_*.md`, `WORKER_*.md` and the other `*_C<number>.md` files | records of the individual work batches; the `*_SHA256.txt` and `*_TRANSPORT.json` files next to them hold the hashes of the sources they certify |
