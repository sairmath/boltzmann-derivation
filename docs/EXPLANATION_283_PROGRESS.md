# Explanation batch 283: actual crowded-segment trace and termination

The Definition13.1(1) trace keeps the original lower M2 selection fixed. Each action records an intact original maximal ov-segment with at least A selected atoms, the selected atom on it and the exact next state obtained by deleting that singleton. The threshold is real, so the original value A = 32*upsilon^(-2) can be used without changing or rounding it.

Finite cardinal descent constructs a terminal execution from any starting state and any positive threshold. The chosen atom exists by the threshold and belongs to the current state by segment intactness. The endpoint is exactly the start minus the recorded choices; chosen atoms are original seeds, never repeat, and the operation count is at most the initial seed count. The final intact-segment threshold is a conclusion, not an input certificate. This count is only a termination bound, not the sharper auxiliary-forest budget of13.2.

Strict target and isolated public audit pass pinned Lean4.32.1 trust=0, warnings as errors, no auto-implicit parameters and default budgets, with at most std3. Elementary replay is the next step. Full13.2 gain,13.3 branches and original13.13/13.23 remain open.
