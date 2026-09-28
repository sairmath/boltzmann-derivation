# Explanation batch 660: Actual lower components have disjoint intact segments

Prove that any lower atoms on one intact maximal segment belong to the same lower bond component in an actual one-way upper/lower partition. Distinct lower components cannot share an intact segment. Consequently deleting any atoms supported in other lower components leaves the retained component's exact whole-state degrees unchanged. This derives the local independence required for sequential Option 2 component cuts, without assuming a segment-disjointness or degree-preservation certificate. Full chronological composition is not yet asserted.

Strict actual-thin target and isolated audits of all public theorems pass pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets. All use only propext, Classical.choice and Quot.sound. Whole (12.11) and general original (13.13) remain open.
