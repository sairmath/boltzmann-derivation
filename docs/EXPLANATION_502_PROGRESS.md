# Explanation batch 502: original S3 components meet the lower layer

Fix any original closed-band atom on an S3 line. If its component missed the lower thin layer, it would lie entirely in the strict middle. Actual Y capture puts its anchor in Y, and component-closedness restricts every path into Y. The component is therefore a subset of the actual Y forest and meets at most one original crossing line. Original line convexity identifies the component for every atom on the selected line.

Both alternatives in S3’s own definition are now impossible: its cycle would be inside that forest, and its connection to another crossing line would violate Y’s unique-line property. Hence the chosen component contains an original lower-layer atom, with the original bond-connectivity witness. No entry-path, lower-intersection or final density input is assumed. Whole (12.11) and general original (13.13) remain open.

Strict target passes pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets. Isolated public audit passes with only propext, Classical.choice and Quot.sound.
