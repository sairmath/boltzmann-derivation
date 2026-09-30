# Explanation 1111: no forbidden elementary shape in actual DOWN

Consumer: Section 14.3 Point 5, specifically the exclusion of 33B, 4 and
44 in (14.30), toward (14.28), Proposition 6.1 and Theorem 1.

Every original port on the root ov-segment has a top port on that segment
at the same atom. For a bottom port, the first original O-serial step
towards the actual top root produces it. That top port is fixed by the
literal regularization. The previously proved three-or-four classification
then gives degree three, including both sides of every split bond.

The original paper connectivity supplies native connectedness, and the
published native-to-atom theorem supplies atom connectivity. Following an
original bond path from the root produces a degree-three witness in every
actual output atom component: surviving bonds preserve output connectivity;
a split bond already has two degree-three endpoints. This handles output
disconnection directly, without assuming connectedness or no-fullness of
the regularized output.

The existing DOWN theorem says that a four-piece could only be cut when
all surviving atoms have degree four. A degree-three component witness
either survives, when the established degree-loss law contradicts four,
or lies outside the state, when the path to it crosses a broken segment
and gives a surviving degree at most three. Thus every actual DOWN
occurrence is not Four. Combined with the existing physical-input complete
run, all its nonempty pieces are Two, Three or ThirtyThreeA, and none is
ThirtyThreeB, Four or FortyFour. The same literal source and run are used.

Validation: three new sources pass in 37.610 / 35.146 / 20.071 seconds.
The two absent published native-connectivity dependencies were verified
unchanged against HEAD and compiled once in 16.646 / 19.107 seconds.
Strict Lean 4.32.1, trust zero, warnings as errors, autoImplicit false,
default budgets. Failure source/log snapshots were preserved before each
repair. The five-declaration isolated audit passes in 37.386 seconds with
only propext, Classical.choice and Quot.sound.

The good-piece lower bound, cycle/two-three witness, actual per-cluster
Choice 2 free-cut execution, unrestricted analytic assembly and positive
physical IN remain to be connected. This batch does not close (14.30)'s
good count, (14.28), P6.1, or Chapter 14. Chapter 15 follows Chapter 14.
Existing Chapters 12-13 results are reused without reopening their scope.
