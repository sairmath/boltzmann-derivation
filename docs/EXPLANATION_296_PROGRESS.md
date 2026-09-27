# Explanation batch 296: actual two-region boundary preservation

The local frozen-focus geometry now combines no-bottom on the current upper focus and entire current lower layer, and no-top on the other upper atoms. This supplies whole-state MONO internally. An actual highest upper singleton preserves the geometry, with the first-anchor exception handled by requiring the old no-bottom condition only off the removed atom.

A subsequent actual degree-two lower cut also preserves it: the proof applies the established degree-two lemma to the union of both no-bottom regions, and uses no-reverse geometry for the other upper atoms. It covers general C/O atoms and does not assume lower properness, absence of upper two-connections, output counts, or a terminal invariant.

Strict target and isolated five-declaration audit pass pinned Lean4.32.1 trust=0, warnings as errors, autoImplicit=false and default budgets, with std3 only. Complete source execution and equation13.3 remain open.
