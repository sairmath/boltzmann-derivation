# Explanation batch 491: the actual Definition 12.13 Y is a forest

The actual Y is a union of exactly the middle components selected by Definition 12.13. Each selected component is acyclic by its predicate. A component of Y lies in the selected middle component containing one of its atoms, because every Y path remains a middle path. Forest monotonicity and the original component decomposition prove that the actual Y itself is a forest.

No Y forest certificate, selected-component rank equality or blanket path preservation is assumed. The existing unchanged Proposition1124 dependency was compiled locally under the same strict settings because its olean was absent; no dependency source was edited. This discharges the Y-forest input for the source-facing actual cleanup. Original Y geometry/attachment and source selection remain further work. Whole (12.11) and general original (13.13) remain open.

Strict target passes pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets. Isolated public audit passes with only propext, Classical.choice and Quot.sound.
