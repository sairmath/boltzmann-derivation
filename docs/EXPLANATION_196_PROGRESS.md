# Explanation batch 196: MAINUD upper/lower pair source geometry

After the chosen lower ov-neighbour is removed, the source unique-segment theorem rules out every surviving upper-to-lower ov-adjacency at the selected upper atom. Cutting that upper atom consequently leaves all surviving lower degrees unchanged. Thus the actual pair endpoint has exactly the lower degrees obtained by the lower singleton cut alone, including intermediate O-atoms on its segment.

The proper lower source and degree-three choice produce the actual singleton single-loss geometry. Exact degree equality and monotonicity of remaining lower bond paths transport it to the real upper/lower pair endpoint. This closes MAINUD (3)(b)'s geometric input without assuming a post-cut invariant, component equivalence, output count or terminal certificate.

Batches 194–196 supply the source geometry for both actual upper cases (a)/(b). Composition with the literal upper elementary prefixes, selection/MONO and the full MAINUD loop and Proposition 13.13 remain outstanding. Full Proposition 12.18 is not claimed.

The target and isolated public audit pass pinned Lean 4.32.1 trust-zero checking, warnings as errors, no auto-implicit parameters, default budgets and linters. Only propext, Classical.choice and Quot.sound occur.
