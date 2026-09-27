# Explanation batch 285: prescribed crowded prefix and degree-two cleanup

Starting with canonical UD, use the exact original threshold A = 32*upsilon(d)^(-2) to produce the crowded trace and its original elementary run. Apply the prescribed actual degree-two cleanup to that same terminal state, and append its original run at the proved common state. The result records both traces, the exact chronological concatenation, initial and final states, singleton outputs, and Four(total) = Four(crowded), since cleanup has zero Four cost.

The output is canonical, has the literal restricted upper/lower partition, still satisfies the same intact-segment threshold, and its full-upper count cannot exceed the initial full-upper count. Those facts are proved from the actual executions. No post-cut canonical assumption or additional final-count assumption is introduced.

Strict target and isolated public audit pass pinned Lean4.32.1 trust=0, warnings as errors, autoImplicit=false and default budgets; the declaration uses only std3. This completes only Definition13.1(1)--(2), not full2CONNUP or its gain. Initial13.3 branches and original13.13/13.23 remain open.
