# Explanation batch 497: thin-boundary bonds are determined by their line

Compare two distinct original bond identities on the same certified particle line. The original edge order places one before the other. At the last serial step before the latter bond, the former parent is at or below the latter child along an original parent chain. Thin-order monotonicity makes this impossible if both bonds cross the same thin boundary from a strictly lower child to a parent at or above the boundary.

Thus the original line owner is injective on those crossing bonds. No edge-injectivity input, path oracle or restriction to a simple bond graph is assumed; actual parallel identities are handled by the original line traversal. This supplies the last bond-identity step of footnote 15. Whole (12.11) and general original (13.13) remain open.

Strict target passes pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets. Isolated public audit passes with only propext, Classical.choice and Quot.sound.
