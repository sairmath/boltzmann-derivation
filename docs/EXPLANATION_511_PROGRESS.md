# Explanation batch 511: the unique original boundary owns every exiting line

An original particle line meeting a lower thin component and the upper-or-middle target has an original boundary bond with that line as owner, by batch 509. If the component has at most one boundary bond, that bond is the specified boundary bond, so every such line has its owner. A lower component attached to upper-thin union Y that fails the original two-boundary-bond test has a singleton boundary; Y is only required to lie in the original strict middle.

These are structural exclusion lemmas for proving the original G predicate. They do not assert that arbitrary S3 candidate bonds end in the final lower part. Whole (12.11) and general original (13.13) remain open.

Strict target and both isolated public audits pass pinned Lean 4.32.1 with trust=0, warnings as errors, autoImplicit=false and default budgets. Public axioms are only propext, Classical.choice and Quot.sound.
