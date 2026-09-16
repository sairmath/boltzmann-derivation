# Remark 4.2 source and representation audit

This audit concerns the locked source and the existing certificate interfaces.
It does not supply an additional dynamics assumption or change a core definition.

## Source freeze and complete context read

- Source: `/Users/alan/Documents/lean/Boltzmann/paper/2408.07818v3.pdf`.
- SHA256: `61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
- The audit read Definition 1.1, Definition 3.7, Definition 3.15 and Remark 3.16,
  Definition 4.1, Remark 4.2, Proposition 4.5, and the complete Appendix A proof
  of Proposition 4.5. Page references below are the printed page numbers.
- Definition 1.1, pp. 3–4: `D_N` uses `|x_i-x_j| >= epsilon`; positions are
  continuous; the velocity at a collision is the incoming, left-continuous
  value; equation (1.2) specifies the outgoing right limit. The printed original
  contact trigger does not include an incoming radial-sign test.
- Proposition 1.2, p. 4, and the convention on p. 5: exceptional configurations
  are discarded. The paper subsequently suppresses exceptional-set distinctions
  for original and modified dynamics. This convention is not an everywhere
  existence theorem for the literal Lean certificate.
- Definition 3.7, p. 27: collisions have exactly two velocity discontinuities;
  the pre-collisional contact condition uses radial coefficient `<= 0`.
  Overlapping configurations are allowed. A pair reaching contact from inside
  with strictly positive incoming radial coefficient does not collide.
- Definition 3.15, pp. 29–30: the gate uses the incoming trajectory on the
  closed prefix `[0,t]`; enabled pairs collide by equation (1.2). Particles with
  no enabled partner satisfy equation (1.3). The event convention is inherited
  from Definition 3.7.
- Definition 4.1 and Remark 4.2, p. 35: the E-gate is constantly true. The
  asserted persistence is literally non-strict `>= epsilon`, including equality
  at the starting time. The remark also asserts preservation of `D_N` and E/O
  agreement.
- Proposition 4.5, p. 35: well-definedness is explicitly up to a null set.
  Its other conclusions include E/O agreement, transport statements, and a
  global collision bound; none of those conclusions may be assumed to prove
  Remark 4.2.
- Appendix A, pp. 186–188: the proof begins on p. 186. On p. 187, item (1)
  lists simultaneous collisions, finite-time collision accumulation, and
  collisions at each fixed time as null phenomena. It attributes this to the
  same proof as Alexander [1]. The proof of items (2)–(3) repeats separation
  persistence without a further argument, then uses *strictly* separated
  initial data to infer E/O agreement. This does not provide an independent
  bridge for every boundary point of the non-strict `D_N`.
- The collision-count argument on pp. 187–188 already uses separation
  persistence to divide the trajectory into intervals with a fixed set of
  overlapping pairs. Using that E-bound to prove persistence would therefore
  be circular unless an independent theorem supplied the E-bound. The argument
  also invokes the extension of BFK to subcollections of contact constraints;
  ordinary hard-ball BFK alone is not that extension.

The references identify Alexander [1] as *The infinite hard sphere system*,
Berkeley Ph.D. thesis (1975), and BFK [15] as *Uniform Estimates on the Number
of Collisions in Semi-Dispersing Billiards*, Annals of Mathematics 147 (1998),
695–708. This audit did not inspect those two independent works, so it does not
attribute any additional exceptional-set theorem to them.

## Exact collision/contact obstruction

Finitely many collision times do not exclude a collision coinciding with an
outward contact of a different pair sharing a particle. Only the colliding
pair receives the elastic radial-sign reversal. The other contacting pair
can acquire an inward relative velocity immediately after that collision.

For example, in a fixed unit direction in dimension two, take diameter one and
three particles with positions `(0,1,2)` and incoming velocities `(1,0,1/2)`
at time zero. Only pair `(0,1)` is pre-collisional. Its elastic update gives
outgoing velocities `(0,1,1/2)`. For positive time use positions
`(0,1+t,2+t/2)`. Pair `(1,2)` starts at distance one, but its distance is
`1-t/2 < 1` for `0 < t < 2`. The only collision is at zero. At time four,
pair `(1,2)` exits contact with positive radial coefficient, so it has no
additional collision. Positions remain continuous; the collision-time
velocity remains the incoming value; exactly particles zero and one have a
velocity jump. In particular, the initial configuration belongs to the
original non-strict `D_N`.

The phenomenon is not intrinsically a time-zero issue. Fix `0 < a < 2`.
For `0 <= t <= a`, use positions `(t-a,1,2+(t-a)/2)` and incoming velocities
`(1,0,1/2)`. For `t > a`, use positions `(0,1+(t-a),2+(t-a)/2)` and outgoing
velocities `(0,1,1/2)`. The sole collision is at `a`. Pair `(1,2)` approaches
contact from inside, attains distance one at `a`, then returns inside.
This version violates the proposed all-starting-times non-strict persistence
with a positive starting time. Its initial configuration is overlapping, as
allowed for E-dynamics.

These are two contacts at the event, but only one actual collision. Thus the
source's exclusion of simultaneous **collisions** does not by itself exclude
this configuration. The example concerns the universal direct certificate
theorem. It does not refute an almost-everywhere theorem: these degenerate
initial data may belong to a null exceptional set.

## Existing Alexander interface and the remaining AE obligation

`Proposition45AlexanderRegularityInput` has one null set `exceptional` with:

- E- and T-well-definedness off that set;
- finite actual collision times on every closed bounded horizon for the same
  selected E- and T-certificates, off the same set;
- separately, nullity of the collision-at-`t` initial set for each fixed `t`.

It has no field excluding a collision coincident with an outward contact of a
different pair, and no field excluding all multiple contacts. Uniqueness of a
certificate is not such a geometric exclusion. The fixed-time nullity fields
cannot be unioned over all real times. Their quantifier order is different
from a single exceptional set controlling the entire trajectory.

A sufficient geometric condition for the usual finite-interval proof would
be: whenever `(i,j)` collides, neither `i` nor `j` is at distance `epsilon`
from any third particle at that time. This is a contact-degeneracy condition,
not a separation or barrier hypothesis. It prevents a collision from changing
the radial velocity of a different pair exactly at that pair's contact. It
includes time zero and all later collision times. A still weaker condition
could allow harmless simultaneous contacts, but proving its sufficiency
would need a separate argument.

To use this route for the requested AE conclusion, a source-justified theorem
must establish that the same selected trajectories satisfy that geometric
condition outside one null set, uniformly in all times. The existing
Alexander package does not state that theorem. A finite/countable union with
its existing exceptional set would then give a common null set; claiming the
condition off its particular unchanged `exceptional` set would require the
corresponding inclusion as well. This audit does not insert either claim as
an assumption disguised as a proved separation theorem.

## Grazing, realization, and optional E/O comparison

`ModifiedDynamicsCertificate.enabled_collisionCoefficient_lt_zero` already
proves that enabled collisions of an actual certificate are strict, despite
the correctly non-strict source gate. A zero-coefficient elastic update is
the identity, and the prescribed left and right limits would contradict the
required velocity discontinuity. The proof must retain this distinction;
changing the definition's `<=` to `<` is not an allowed repair.

Consequently a total `ExtendedDynamicsRealization`, which provides a literal
certificate for every ambient initial configuration, is stronger than the
paper's AE realization and encounters grazing configurations for which no
such certificate exists. Any conditional result using a supplied total
realization must leave that premise visible. Deriving the requested result
by exploiting inconsistency of that premise would not prove the dynamics
assertion from real trajectories.

`OriginalHardSphereTrajectory.contact_is_collision` is an independent exact
obstruction to the optional E/O conversion. It requires an original collision
at every contact, without a radial-sign restriction. Already two particles
at distance `epsilon` at time zero with strictly separating velocities admit
the collision-free affine E-trajectory and remain nonoverlapping. Their
velocity paths are continuous, so that same trajectory cannot satisfy the
original contact-is-collision field. Non-overlap alone cannot construct an
`OriginalHardSphereTrajectory`. A correct AE comparison needs an explicitly
justified regular initial domain and every original-certificate field before
invoking trajectory uniqueness.

No BFK input is needed for a local free-flight/contact proof. No E/T
conclusion, separation predicate, outgoing boundary replacement, or additional
axiom has been accepted as an external premise in this audit.
