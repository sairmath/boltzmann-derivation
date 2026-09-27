# Explanation batch 533: Charge physical atom loss to actual deletion steps

The certified atomEquiv identifies original physical atoms other than the literal deleted site with the target physical atoms. Each surgery loses at most one atom in a queried layer. Induction gives original physical atom count <= current physical atom count + the same prefix stepCount. No arbitrary removal trace, atom budget, refinement or forest is assumed.

Strict actual-thin target and isolated audits of all public theorems pass pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets. All use only propext, Classical.choice and Quot.sound. Whole (12.11) and general original (13.13) remain open.
