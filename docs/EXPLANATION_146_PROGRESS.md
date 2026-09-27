# Explanation batch 146: reuse the proved contact aggregation

The two existing private arithmetic aggregation lemmas are now public:
pair-contact weight is bounded by actual pair plus internal-pair counters,
and exceptional-contact weight by actual Two-in-A counters. Their bodies
and hypotheses are unchanged, as are every existing lower-cycle theorem.
The original Run has distinct actual records, so the finite-set sums are
the original literal list counters.

This exposes a shared combinatorial calculation for the upper consumer;
the upper source derives its contact assignment and capacity geometrically
before calling these lemmas. No numerical premise is added to an original
source or final obligation theorem.

The changed target and all six public declaration audits pass pinned Lean
4.32.1 trust-zero checking, warnings as errors, no auto-implicit parameters,
default budgets and linters. Only propext, Classical.choice and Quot.sound
occur. Both newly public names are registered.
