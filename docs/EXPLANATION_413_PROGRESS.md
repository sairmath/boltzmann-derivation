# Explanation batch 413: original bounds through actual Stage 4 and raw replay

Run the existing actual Stage 4 raw source and detached cleanup once, retaining its unrounded crossing lower bound. Test that produced source at the original Stage 5 threshold. The large branch is unchanged. The small branch invokes batch 411 on precisely the generated geometry and budgets, then literally replays that same terminal tally through the same cleanup and Stage 4 trace.

The complete original-input raw tally inherits K <= 5*ALL33 + H+X and rho/35 <= ALL33 in the small branch. Exact Four accounting, no44 and original-lower 33B classification are retained. There is no native D, assumed terminal gain, stronger constant or new execution. General Proposition 13.13 is still separate.

Strict target and isolated public audit pass pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets, with std3 only.
