# Explanation batch 126: actual whole-component confinement

Every cut in a fixed-focus upper trace stays in the original ordinary
whole-state component containing its focus. For each later pair this is
proved from current-state inclusion and actual ov-neighbour monotonicity,
not inherited from the first cut or assumed from membership in the original
region. The partner may leave the region while remaining in its original
component. Every other current atom is retained.

Whole-state degree-two cleanup is also confined to that component. The
existing direction-independent component isolation lemma preserves all
outside degrees, which originally differ from two. The existing cleanup
localization proof therefore applies to the same actual cut list. Combining
these facts through the new region trace confines all successive phases and
cleanups and retains every original outside component. No restriction of a
carrier is treated as an executed cut.

The new module and three-declaration audit pass pinned Lean 4.32.1 trust-zero
checking with warnings as errors, no auto-implicit parameters, default
budgets and linters. Only propext, Classical.choice and Quot.sound occur.
The result supports the forthcoming single-three-component UP finishing
and region-cycle counts; no such finishing or gain is asserted here.
