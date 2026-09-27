# Explanation batch 493: actual Y components and unique crossing line

Prove directly from Definition 12.13 that Y is closed under middle bonds. The component of every atom of Y is exactly its selected original middle component: inclusion maps Y paths into the middle, and closedness restricts middle paths back to Y. Thus the original selected-component predicate, including acyclicity and its singleton crossing-line intersection, remains valid for each actual Y component.

This discharges the tc15YMeetsUniqueLine source obligation for every subset of the original crossing set. There is no assumed component equality or uniqueness certificate. Original upper attachment, segment geometry, selected-line density and the remaining original-D assembly still require work. Whole (12.11) and general original (13.13) remain open.

Strict target passes pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets. Isolated public audit passes for all three public declarations with only propext, Classical.choice and Quot.sound.
