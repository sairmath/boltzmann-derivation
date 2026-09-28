# Explanation batch 674: Exact decision balance on the same actual trace

Every given genuine component step preserves the required current structural invariants and satisfies initialDecisionCount = stepCost + nextDecisionCount. Induction along the same changing-carrier trace telescopes this identity. An empty terminal lower region has no component class, so any exhausting trace cost equals the initial current decision count.

This does not assert that arbitrary tallies in the bare relation have the producer's Four/shape properties; those remain supplied by batch 667. No native/source G equality is assumed.

Strict actual-thin target and isolated audits of all public theorems pass pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets. All use only propext, Classical.choice and Quot.sound. Whole (12.11) and general original (13.13) remain open.
