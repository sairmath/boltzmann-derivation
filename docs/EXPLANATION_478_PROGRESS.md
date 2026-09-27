# Explanation batch 478: full-one-bond forest attachment is derived

Two crossing bonds whose added-part endpoints lie in the same component also lie in the same original lower component. The full-component clause makes both original segments intact; hence both bonds lie in that component's intact boundary set. Its exact cardinality one, part of the definition of the full-one-bond part, makes the two bonds equal. Applied to the actual Option 1 added part, this discharges its ForestUnionUniqueAttachment condition outright.

No merge-count, terminal uniqueness or final forest conclusion is assumed. Source thin/Y forests and original Y attachment are the remaining structural inputs for canonicality. Whole (12.11) and general original (13.13) remain open.

Strict target passes pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets. The isolated public audit passes with only propext, Classical.choice and Quot.sound.
