# Explanation batch 78: lower properness on the actual free complement

Whole-state ov-parenthood between retained actual free-output atoms is
equivalent to original ov-parenthood under the literal atom decoder. The
forward and backward directions use the exact free-output visibility law,
port ownership and side preservation, and injectivity of the atom decoder.
This applies to arbitrary selections and includes the inherited end cases.

For the actual Stage 4 free complement, every native lower ov-path of
length at most two maps to the same original lower path. Exact degrees
therefore let the original lower separation condition identify the native
degree-three endpoints. Together with the already proved native lower
forest, this establishes `proposition1218StageThreeOvProper` for the same
literal lower partition on the new carrier.

The new module passed strict pinned Lean 4.32.1 compilation with default
budgets and linters. Both public declarations passed the targeted
trust-zero audit using only `propext`, `Classical.choice`, and `Quot.sound`.

Good-connection loss, phase-dependent weak-degeneracy transport, cumulative
Four charging and the terminal changing-carrier Stage 4 iteration remain
open. This batch supplies structural lower properness without assuming
any of those conclusions.
