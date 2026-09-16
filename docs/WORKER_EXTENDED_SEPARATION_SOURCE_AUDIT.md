# Remark 4.2: positive proof source and regularity audit

## Locked source

The paper is arXiv:2408.07818v3, read from
`/Users/alan/Documents/lean/Boltzmann/paper/2408.07818v3.pdf`.
Its SHA256 is
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
All paper page references below are printed page numbers.

The complete relevant context was read: Definitions 1.1, 3.7, 3.15 and
Remark 3.16; Definition 4.1, Remark 4.2 and Proposition 4.5; and the complete
Proposition 4.5 proof in Appendix A, pp. 186–188.

## Exact paper map

| Source | Content retained by the positive proof |
| --- | --- |
| Definition 1.1, pp. 3–4, equations (1.1)–(1.3) | Dimension `d >= 2`, positive diameter, the original Euclidean distance, and the closed domain `D_N` defined by all distinct-pair distances being at least the diameter. Positions are continuous. Collision-time velocities are incoming and left continuous; the elastic update specifies the outgoing right limit. |
| Proposition 1.2, p. 4, and the convention on p. 5 | Regular dynamics are considered outside exceptional null sets. The paper subsequently suppresses these distinctions for modified dynamics too. The Lean statements must retain the exceptional-set quantifiers. |
| Definition 3.7, p. 27 | Admissible trajectories may have overlapping pairs. The pre-collisional sign is non-strict. An actual collision has exactly two discontinuous velocities and satisfies the elastic law. |
| Definition 3.15, pp. 29–30, and Remark 3.16, p. 30 | The rule sees the closed incoming history `[0,t]`. Enabled pairs collide; a particle without an enabled partner satisfies the actual free-flight differential equation. Modified dynamics are declared well-defined up to null sets. |
| Definition 4.1 and Remark 4.2, p. 35 | The E-governing property is constantly true. The desired conclusion is the non-strict assertion: after a pair attains distance at least the diameter, its distance remains at least the diameter. This implies preservation of the original `D_N`. |
| Proposition 4.5(1), p. 35; Appendix A, p. 187, item (1) and its proof | E/T regularity excludes simultaneous collisions and finite-time collision accumulation almost everywhere. Collision-at-a-fixed-time nullity has a separate fixed-time quantifier. The proof invokes the same proof as Alexander [1]. |
| Appendix A, p. 187, proof of items (2)–(3) | The separation assertion is used to derive domain preservation and E/O agreement. Its proof must come from the actual E equations and regularity; it is not an external input. |
| Appendix A, pp. 187–188, proof of item (6) | The E global collision-bound argument already uses separation to partition the motion according to the overlapping pairs. That argument is not used as a premise of the local separation proof. BFK is unnecessary here. |

The paper's later use of strictly separated initial data in the Appendix
argument does not change the present target: the starting distance and the
preserved domain use the original non-strict inequality throughout.

## Alexander primary source and the contact geometry

Primary scan: [Roger Keith Alexander, *The Infinite Hard-Sphere System*,
LBL-4801](https://escholarship.org/content/qt77b0c501/qt77b0c501.pdf),
[UC/LBNL record](https://escholarship.org/uc/item/77b0c501).
The scan was inspected through the web PDF tool. A direct local download
returned an empty response; no local PDF SHA256 is claimed.

The finite-system chapter treats a bounded three-dimensional region with
reflecting walls (p. 13). Its bad set `D` includes shared-particle double
contacts and grazing contacts, with additional wall strata (pp. 16–17).
The triple-contact equations involve positions, without a radial-sign test.
Theorem II.B.1(b), pp. 18–19, excludes `D` on each finite horizon;
Theorem II.B.2, pp. 19–20, gives one full-measure all-time regular domain.
Proposition II.B.2, pp. 27–28, treats initial states reaching `D`;
Proposition II.B.3, pp. 28–29, treats global continuation and accumulation.
Printed pp. 16, 19, 27, and 29 are PDF pages 23, 26, 34, and 36 respectively.
These statements are not verbatim theorems for overlapping E-dynamics in
arbitrary dimension.

In the current repository, `CollisionQuotient.lean` formalizes the wall-free
geometry by the following existing definitions:

- `ActiveContact epsilon z i j` means distinct labels and distance exactly
  `epsilon`.
- `HasTripleContact epsilon z` means that one label has two distinct active
  contact partners.
- `ActiveContactsFormMatching epsilon z` means that every label has at most
  one active contact partner; disjoint simultaneous contacts are allowed.
- `activeContactsFormMatching_iff_not_hasTripleContact` proves the exact
  equivalence between matching and absence of that triple-contact geometry.

This is a condition on the actual positions at one time. It assumes neither
separation persistence nor the desired domain invariant. Its statement makes
sense for overlapping initial configurations and does not replace them by
points of `D_N`.

## Explicit external regularity boundary for E-dynamics

The positive finite-horizon proof uses two independent regularity facts:

1. The actual collision-time set on the closed horizon is finite.
2. The actual active contacts form a matching at the relevant times.

The existing `Proposition45AlexanderRegularityInput` provides the first fact
on every bounded horizon, off one common exceptional null set for its SAME
selected E-realization. It also provides well-definedness and uniqueness.
It does not contain the second fact, and finite collision counts do not
imply the second fact.

The supplemental input is therefore explicitly the **E-dynamics extension
of Alexander's singular-contact avoidance**, corresponding to the proof
method invoked by Appendix A, p. 187. It requires, for the same chosen E
certificates and the same common exceptional set, matching active contacts
at every nonnegative time. The thesis supplies the ordinary-dynamics source
geometry; extending that avoidance result to overlapping E-dynamics in all
`d >= 2` remains an external mathematical premise. The paper does not print
this matching formulation verbatim. The worker does not claim to derive it
from the existing finite-count interface or to formalize the transfer of
Alexander's argument.

The original regularity package and this supplemental premise must be
supplied jointly with a common null set. This is not a theorem that any
previously chosen exceptional set already contains all singular-reaching
initial states. The extension premise must remain visible in every AE
separation and AE domain-preservation result.

No supplemental premise says that a pair stays separated, gives a barrier
inequality, assumes a per-interval distance conclusion, or assumes an E/T
transport, semigroup, comparison, or cluster theorem. Those conclusions
cannot be hidden inside the external regularity boundary.

## Internal proof content and quantifier order

On a finite regular horizon, actual collision-free motion is affine by the
certificate's derived free-flight theorem. Position continuity supplies
closed endpoints, while actual outgoing limits determine the slope after a
collision. For the colliding pair, equation (1.2) reverses the incoming
radial sign. The matching condition ensures that another contacting pair
cannot share a participant of that collision. This is the geometric reason
that the endpoint step can be proved using the actual equations.

The finite argument must keep time zero, equality at the diameter, and both
closed endpoints. The non-strict pre-collisional gate is unchanged. Actual
grazing collisions are excluded internally by the combination of the
elastic identity update, one-sided continuity, and the required velocity
discontinuity; the definition is not changed to a strict gate.

After applying the finite theorem on every bounded horizon, the common null
set is removed once. The resulting AE quantifier precedes all original
particle labels and all starting and query times. Fixed-time collision
nullity is never unioned over an uncountable time set. The corollary for
`D_N` applies separation to every distinct pair starting at time zero of the
SAME certificate. No trajectory is reselected and no incoming event value
is replaced by an outgoing representative.

The optional E/O comparison is a separate task. It requires constructing
every field of `OriginalHardSphereTrajectory`, including
`contact_is_collision`, before using original trajectory uniqueness.
Separation and non-overlap alone do not supply that field.
