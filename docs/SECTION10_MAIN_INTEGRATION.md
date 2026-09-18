# C526: Section 10 structural delivery integration

## Exact history and preservation

Main parent: `f0e6181f9a4d28b01f5ec08c2361817b72ba8dc0` (verified C525).
Worker parent: `72454c468904976ffd2d28ae765fdf9d601465a2`.
Common base: `60b214e02988b1d21598705948347951c3d7afb5`.

The full worker history is retained, not a last-commit cherry-pick. All
3439 existing main Lean sources and all 35 incoming sources remain
byte-identical to their respective parents. No core definition or theorem
was changed for compatibility. Both declaration registries are exact-once
unions, adding 204 names. The generated umbrella has 3474 imports;
blueprint and audit counts are 23364 and 21211. The toolchain, dependency
lock and verification scripts are unchanged. Protected main edits and
untracked head-removal drafts are excluded.

The path-sorted 35-source SHA-256 manifest has digest
`d6e3c627e221e9af2cafbe5939ce1bcb1e67ae924c5694eb158316e88b81994d`.
Each source hash is retained in the worker's statement-freeze contribution.
The original worker status and review documents are preserved as historical
worker evidence, distinct from the fresh merged-tree evidence below.

## Established scope and retained boundaries

See [the worker ledger](WORKER_SECTION10_STRUCTURAL_STATUS.md) and
[the source review](SECTION10_STRUCTURAL_REVIEW.md).
The locked paper's complete relevant context was checked on printed
pages 29--32, 54--55 and 95--99, including visual review of pages 96--98.
The locked PDF SHA-256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

- Actual initial-link path-forest normalization gives pointwise and finite
  family bounds, a position-independent candidate family and uniform
  small-parameter conditions. Arbitrary candidates need not be forests.
- Original physical layer intervals, component unions and connection
  composition now have the required exact structural bridges.
- Regular exact-F structural clauses (3)--(9), including nonempty initial
  links and the regular top endpoint, are supplied in their stated scope.
  The error-class cap and clause-(9) recovery are still restricted below
  the top; error-top recollision remains a gap.
- Existing Section 11/12 consumers discharge the corresponding structural
  fields. Their fullness, physical, NoTwo, execution, reachability and
  completion premises remain where stated. An inherited lifespan field
  is not a new universal source derivation.

This is not full Proposition 10.4(1)--(2), Proposition 7.2, refined-layer
construction or the general Section 9 analytic replacement argument.
No Alexander/BFK proof task is transferred back to root.

## Fresh verification

Session 33156 actually exited zero after all 38 commands: full build,
35 individual source checks, regenerated umbrella and global axiom audit.
Every strict invocation used the actual file path with
`--trust=0 -DwarningAsError=true -DautoImplicit=false`.
The verified index was `70e7ab14b4cef0835bbf0bb3214117bcda31185f`.
The complete command-receipt SHA-256 is
`71c8666e83ff3db809ae3adca86c1ac3e7c5745bcef50c66bf952ec01b4972a1`.
The 12130-job build took 238.135 seconds and its log hashes to
`8e9bb6ca1ffb32759174e25188006d07f5c5aad01b579642cd618c3af38d2ba8`.
All source/umbrella strict logs were empty; the global audit log hashes to
`c92d5ce6d7034710e3df5800bef507792095cddebb6e70c5b6fadd8c573f1f90`.
Only propext, Classical.choice and Quot.sound occur.
Independent index/source/registry preservation review passed.

The final documentation-only delta is followed by the unchanged full
`scripts/verify.sh` on a stable intended index. Its actual exit, final
index and log digest are recorded in the merge commit message; no commit
is made on a pending or failed gate. No GitHub push is authorized here.

Next integration is the conditional Section 15 checkpoint at `9616ad9a`,
including its missing public registration. Root's proof queue resumes
after that integration; neither delivery closes the whole paper.
