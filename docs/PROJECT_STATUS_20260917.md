# Project status and integration boundary (2026-09-17)

This is a dependency-based status snapshot, not a completion percentage.
Line counts, declaration counts, page mentions and the number of commits
do not measure closure of the paper.

## Main checkpoints and this integration

- C527 combines conditional Section15 worker9616ad9a with verified C526
  53ffc448. All105sources, umbrella and global audit pass fresh strict
  checks; build passes, and session93940 actually exited zero. One omitted
  public registration is repaired. See [the record](SECTION15_MAIN_INTEGRATION.md)
  and [remaining work](WORKER_SECTION15_CONTINUATION.md). Final full gates
  precede the local checkpoint. This is not whole Section15/P6.3 closure.
- C526 integrates Section10 worker72454c46 with verified C525f0e6181f.
  All35sources/umbrella/audit strict checks and build passed with actual
  session33156 exit zero; final full intended-index gates precede commit.
  [The record](SECTION10_MAIN_INTEGRATION.md) preserves all residual premises.
- C525 integrates the full Alexander/BFK branch through `eddcda42` on verified
  C524 `26157c01`. Fresh full gates and all404sources/umbrella/audit strict
  checks passed, with recovery ROOT97435 reaped exit zero. See
  [the integration record](ALEXANDER_BFK_MAIN_INTEGRATION.md) for exact scope,
  time-shift compatibility and the remaining source-interface obstructions.
- Previously verified main C522: `96e8dc6adc91616e15953491e6139ae82410cbe2`,
  pushed to origin/main during this integration.
- Verified and pushed C523: `4b18af122aff786b8f486dcfd375d9bcdd36c908`,
  proving actual post-head assembled-trajectory continuation on the original clock.
- Compact-transfer worker `a247ac6a809f28590aaccf8c7e142156f3a66637` is
  included through merge C518 `60b214e02988b1d21598705948347951c3d7afb5`.
- The Section 11 delivery is integrated as its full dependency branch,
  through `dc2060397aa6ad1f0af78e7ba20b5fdbf65b7942`. The new theorem was
  already committed at `23fd5ee3ec6857bff82464e7a6071ea739e1cd2b`;
  `0df3d023` registered it and `7b36b324` recorded verified evidence.
  The final document-only commit corrects the scope of its paper mapping.
- Relative to the common integration base `2511e59d`, that worker delivers
  139 new Lean modules and 487 additional public declarations. The existing
  ToyGoodness change is documentation-only. Both registries retain the
  semantic union, and the umbrella is regenerated rather than hand-merged.
- The Chinese review response outside the repository, ignored scratch,
  local logs and the unrelated PARALLEL_WORK_SPLIT working-tree edit are not
  included in the merge.

## What the Section 11 result proves

[The quantitative theorem](../Boltzmann/Molecule/Cutting/ToyLayerProposition1124Closure.lean)
uses the original successive maxima of (11.20), exact-F membership,
fullness, empty initial links, layer forests, the displayed numerical
conditions and zero exceptional components. For ONE subset P of original
cross bonds it proves the structural conclusions, genuine distinct partner
witnesses within the same lower component, and

```text
(C - 2 * C'^ell) * rho'' < C * |P|,
4 * C'^ell <= C -> rho'' < 2 * |P|.
```

It introduces no upper-atom coverage premise. It does not prove the printed
coefficient-one lower bound. The path candidate refutes that assertion in
the audited finite-incidence interface; it is not a counterexample
discharging the complete printed source context. Its existing physical
realization results should not be confused with a proof of every remaining
unsplit-Q/prescribed-flow/nonzero-integral condition.

Definition 12.12 changes the counted source set, and Proposition 12.15(3c)
concerns the actual Option-1 output, different regions, rho-triple-prime
divided by four, and a degree-three alternative. The toy theorem does not
close that full proposition. The worker also supplies actual-cut and
weighted-gain endpoints for the four special two-layer models, with their
explicit model and goodness hypotheses. These are not a proof that every
general multilayer input satisfies one of those endpoint hypotheses.

## Current dependency frontier

| Workstream | Established progress | Still required for the full derivation |
|---|---|---|
| Alexander/BFK | Actual ordinary regularity constructor, genuine physical reflection bound, pointwise E bounds and concrete particle-count history consumers; C525 merged-tree strict/full checks passed | First-band source contract, ambient prescribed governing-rule identification and atom/particle interpretation; all new proofs/interfaces, including subsystem/window restriction, are externally owned |
| Definition 7.3 / Proposition 7.5 | Regular residual-Dirac compact-test integrability and coordinate transfer; original-volume compact approximants; local finiteness, regularity, uniqueness and restriction to the literal strict time domain | Noncompact source-input integrability, the physical prescription/event identity, unrestricted Delta and arbitrary fixed-end interfaces |
| Actual head removal | Literal strict time-prefix/gate transport and post-head assembled-trajectory equality on the original clock | Governing-flow continuation and the complete physical indicator recursion; ignored collision/regularity drafts are not delivered results |
| Section 5 / Proposition 3.25 | Extensive actual carrier, measure, orbit, component and factorization bridges | Full remaining P5.16/weighted (5.88) identities and their exact class-sum/source integration |
| Sections 8--9 | Genuine cut-state regularity, degree/fixed-end identities and source-support goodness preservation | Complete general elementary-piece integral/gain chain and Proposition 9.7 |
| Section 10 | C526 integrates35modules/204declarations at72454c46; all incoming sources unchanged, fresh build/strict checks passed | Source smallness/fullness/physical/execution inputs and error-top recollision gap remain; not full P10.4/P7.2 or analytic initial-link replacement |
| Sections 11--13 | Reviewed toy actual-cut and quantitative selection results; separate Section-12 worker branch exists | Full general reduction, exceptional components, fixed ends and general cutting/quantitative-gain integration; worker branches are not automatically verified main results |
| Proposition 7.2 | Corrected finite-root-fiber injections and finite size/rho sum bounds | Quantitative uniform counting and its faithful real-scale/small-epsilon bridge remain conditional |
| Sections 14--15 | Boltzmann solution/norm groundwork; C527 actual closures, SELECT2, qualified TRANS/MAINTR executions, same-trajectory G(q) and actual growth counts | Physical realization/NoTwo, Y1 and degeneracy splitting, full P15.10/P15.1 including nonfull inputs and subcase/good-bad bounds, corrected physical (3.20) to P6.3; general tree-cancellation/comparison estimates |
| Main estimates and Theorem 1 | Concrete classical target, exact normalization/representative and integrability bridges, conditional reductions | General estimates 6.1--6.3 and the final correlation-error bound; the actual Theorem-1 conclusion is not constructed |

The numerical-estimate records in
[the representation-neutral interface](../Boltzmann/Estimates/Proposition325RepresentationNeutralMainEstimates.lean)
still carry the principal bounds as fields. Partial cases and adapters must
not be counted as the general bounds. The actual classical target remains
[TheoremOneClassicalConclusionAtRate](../Boltzmann/Main/TheoremOneClassicalStatement.lean);
the implication theorems there package a supplied proof rather than provide it.

The local classical-solution constructor still has a `LatticeBallsCover d`
hypothesis. The current literal cover satisfies
`LatticeBallsCover d <-> d <= 4`; this route alone therefore does not cover
the full paper range d >= 2. A source-faithful all-dimension route is still
needed where that cover is used.

## Existing ownership and GitHub handoff

Repository: https://github.com/sairmath/boltzmann-derivation

The existing Section-10 owner delivered the
[long-horizon structural assignment](WORKER_SECTION10_STRUCTURAL_HANDOFF.md)
at `72454c46`, integrated on verified local main as C526 `53ffc448`.
The user also authorized integrating conditional Section15 `9616ad9a` as
C527. Its missing registration is fixed; fresh build and all105source,
umbrella/audit strict checks passed. Final full gates precede checkpointing.
Its completed work does not mean all Section15 or P6.3 is closed.
General cutting/UD work and the toy work retain their existing owners.
Claude's Section-12 tip `a2156fd7fe09b1cc2ffdc30193df6517016813db` is not
an ancestor of the reviewed main baseline; this integration does not merge it.
Codex retains the analytic/physical bridges and main integration.

The exact Alexander/BFK branch `eddcda42` has been reviewed and its complete
combined-tree verification passed in C525. All NEW Alexander/BFK proof and
interface work belongs to another worker; root only integrates delivered
results. No extra remote branch is silently merged merely because it exists.

Future handoffs should cite the repository URL, a verified base commit,
repository-relative owned paths, a concrete endpoint and verification gates.
Do not send a remote worker only a local worktree path.

## Integration verification

Fresh merged-main verification ROOT28739 actually exited zero for the
unmodified ten-stage script and subsequent strict compilation of the new
quantitative theorem and regenerated umbrella. Both strict commands used
`--trust=0 -DwarningAsError=true -DautoImplicit=false` and produced no output.
The intended index was `dfc5bab44338cf6463ce7d075b81c80c61954361`;
later receipt changes are documentation-only.

The complete checks covered 11,691 build jobs, 3,035 modules, 3,036 Lean
files, 6,418 internal edges, 18,762 axiom-audited declarations and 20,915
blueprint declarations. Only propext, Classical.choice and Quot.sound occur.
English documentation and link checks passed; the existing script explicitly
skipped the absent Examples target. The gate-log SHA256 is
`a51d31f2d4d4fb2ef8eea037890c2eb71a059d71c40804ff5e5b6635d55dd9c6`.

An earlier memory-contended root build was deliberately interrupted, not
counted as a gate pass. An independently audited matching Cutting-only
worker cache was then reused without deletion or trace rewriting, followed
by the fresh original checks above. Other workers were not interrupted.
The detailed C524 ledger records that distinction; cache reuse itself is
not proof-verification evidence.
