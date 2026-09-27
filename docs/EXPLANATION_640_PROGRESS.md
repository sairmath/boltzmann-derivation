# Explanation batch 640: Literal ordered-band region readers without geometry

The actual ordered free-band construction reads the original upper, lower, outside, isolated and Y regions literally. It also identifies the native Definition 12.14 V carrier with the preimage of original V, using the actual parent order and strict middle condition. No Opt1Geometry premise or changed source carrier is used.

Strict actual-thin target and isolated audits of all public theorems pass pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets. All use only propext, Classical.choice and Quot.sound. Whole (12.11) and general original (13.13) remain open.
