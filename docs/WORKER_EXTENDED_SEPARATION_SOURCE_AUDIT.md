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

## Closed external regularity boundary after mainline C482

The existing Alexander input remains explicit. No extra E contact-matching
field is required by the completed AE theorem. Mainline proves a weaker
geometric fact internally: at an actual collision, no third particle is in
radius contact with either participant, uniformly over finite genuine
E histories outside one initial null set.

The deterministic theorem
`ExtendedDynamicsCertificate.separated_on_finite_horizon_of_noThirdContact`
uses actual collision finiteness and that actual-event geometry. The
AE theorem `ae_allExtendedCertificates_separationPreserved` supplies the
geometry from `BareExtendedEventThirdContactExclusion.lean` and transfers
finite collision counts from the Alexander-selected trajectory to every
E certificate using the existing same-rule uniqueness field. It does not
require matching of all contacts. The ordinary Alexander thesis geometry
described above provides source context, not an additional premise in the
completed interface.

The old total input's `toAERegularityInput` conversion selects exactly the
same E certificate. The three adapted AE separation/non-overlap theorems
therefore use only that existing input. The original input contains E/T
well-definedness, finite collision counts, and fixed-time nullity; unused
T fields remain visible in its type. No BFK or desired E/T conclusion is
introduced as a new premise.

Legacy finite and pointwise lemmas requiring `ActiveContactsFormMatching`
or `ExtendedContactRegularity` remain sufficient conditional results.
They are not used by the strengthened AE interfaces, and their additional
hypotheses are no longer residual obligations of this task.

## Internal proof content and exceptional-set quantifiers

The actual elastic law gives outgoing separation of a colliding pair.
For a touching noncolliding pair, actual-event third-contact exclusion
rules out a jump caused by another collision involving either participant.
Their continuous velocities and the original E gate then force the
outgoing radial sign. For a proposed crossing from distance greater than
the diameter, position continuity produces a contact inside a collision-free
interval, where the same E gate excludes the crossing. Finite concatenation
retains the non-strict inequality, both endpoints, time zero, and incoming
event values.

One initial AE quantifier precedes every certificate, particle pair, and
starting/query time. The non-overlap corollary starts at time zero on that
same certificate. Fixed-time nullity is not unioned over uncountably many
times, and no new trajectory is selected.

For a pointwise adapter, let Z be the original exceptional set and let F
be the set of initial states where some genuine E certificate fails
separation. Mainline proves F null. The adapter defines Z' = Z union F and
proves Z' null, then states pointwise separation and original closed D_N
preservation on its complement. It does not assert that the original Z
already contained F. This explicit enlargement is the only change to the
pointwise regular domain.

No new project axioms or core definitions are added. Subsequent collision
event measurability and already completed E/O comparison are separate
from this Remark 4.2 closure.
