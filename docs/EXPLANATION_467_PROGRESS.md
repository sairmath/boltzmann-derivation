# Explanation batch 467: construct native band Option 1 geometry from the source

The source setup uses its actual physical layers and already constructed thin indices. The free band gets its actual output layers, canonical output bond orientation, literal index reader and literal preimage of Y. Exact readers are proved for upper-or-Y, Y-or-V, outside, isolated, Y and the open middle. Native V is identified by the actual convex bond/component construction, not assigned by fiat.

The original source Opt1Geometry now derives native Opt1Geometry on this same actual free band: strict boundary order, Y containment, global parent-thin order and both maximal-segment clauses are transported through their literal readers. Native fullness and whole native carrier equal to the closed interval are also proved. Thus batch 461's native geometry is no longer a caller-supplied extra condition when the original thin source geometry is available. Original source Y/segment selection still comes from the upstream Proposition 12.13 work; whole (12.11) and general original (13.13) remain open.

Strict target and isolated public audit pass pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets using the local actual-thin overlay for the existing free-fullness dependency, with std3 only.
