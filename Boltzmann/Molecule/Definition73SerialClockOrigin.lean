module

public import Boltzmann.Molecule.Definition73LocalVectorDelta

/-!
# Definition 7.3 serial geometry under an exact clock-origin change

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.4),
printed page 64, and the virtual-phase interpretation in Remark 7.4.

Changing the event clock from `time` to `time + origin` requires applying
free transport by `-origin` to each virtual time-zero phase. The relative
separation at the event is unchanged, hence the actual contact normal is
unchanged. The same operation on the actual serial output commutes with
the C- or O-atom update, in the original first/second strand order.

These are pointwise identities of the already defined totalized functions,
for every dimension and every real diameter, time, and origin. In particular
they do not require positive diameter, contact, an incoming sign, or a
unit-normal premise. They do not assert an event on such arbitrary input.

No radial-time measure, kernel pushforward, integration formula, normalized
mass, physical-indicator covariance, or source/input-Q equality is claimed.
The negative free-transport shift here changes the clock origin and does
not resolve the separate literal input-sign issue in equation (7.8).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

/-- Simultaneously translating the event time and inversely transporting
both virtual phases preserves the actual oriented contact normal. -/
theorem definition73ContactNormal_clockOrigin {d : ℕ}
    (epsilon time origin : ℝ) (incoming : PhasePoint d × PhasePoint d) :
    definition73ContactNormal epsilon
        (time + origin,
          (Kinetic.freeTransport (-origin) incoming.1,
            Kinetic.freeTransport (-origin) incoming.2)) =
      definition73ContactNormal epsilon (time, incoming) := by
  change epsilon⁻¹ •
      ((incoming.1.1 + (-origin) • incoming.1.2) -
        (incoming.2.1 + (-origin) • incoming.2.2) +
        (time + origin) • (incoming.1.2 - incoming.2.2)) =
    epsilon⁻¹ • (incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2))
  congr 1
  module

/-- The exact serial output is covariant under the same clock-origin
change for either original atom kind. Both outgoing slots are inversely
transported, with no branch swap or incoming/outgoing reversal. -/
theorem definition73SerialOutput_clockOrigin {d : ℕ} (kind : AtomKind)
    (epsilon time origin : ℝ) (incoming : PhasePoint d × PhasePoint d) :
    definition73SerialOutput kind epsilon
        (time + origin,
          (Kinetic.freeTransport (-origin) incoming.1,
            Kinetic.freeTransport (-origin) incoming.2)) =
      (Kinetic.freeTransport (-origin)
          (definition73SerialOutput kind epsilon (time, incoming)).1,
        Kinetic.freeTransport (-origin)
          (definition73SerialOutput kind epsilon (time, incoming)).2) := by
  cases kind with
  | C =>
      dsimp only [definition73SerialOutput]
      rw [definition73ContactNormal_clockOrigin]
      apply Prod.ext <;> apply Prod.ext <;> first
        | rfl
        | (dsimp only [Kinetic.freeTransport]; module)
  | O => rfl

end

end Boltzmann.Molecule
