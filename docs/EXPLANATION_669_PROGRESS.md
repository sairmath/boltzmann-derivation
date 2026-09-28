# Explanation batch 669: Literal retained boundary counts after another lower-component cut

Restricts the actual fixed-output bond embedding to boundaries whose source maximal segments survive and proves an exact boundary-cardinality equality. Distinct lower components cannot share an intact maximal segment. Fullness of the lower region therefore proves that cutting one component preserves all boundary segments of every other component, giving the exact retained boundary count on literal endpoint preimages.

The result concerns literal preimage regions; the correspondence of these regions with actual remaining component classes and its iteration to original G remain separate obligations. No final count or gain is assumed.

Strict actual-thin target and isolated audits of all public theorems pass pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets. All use only propext, Classical.choice and Quot.sound. Whole (12.11) and general original (13.13) remain open.
