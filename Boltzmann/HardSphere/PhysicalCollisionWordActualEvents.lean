module

public import Boltzmann.Molecule.PhysicalCollisionWordIncidence
public import Boltzmann.HardSphere.RegularStrictCollisionEventEnumeration

/-!
# Literal actual events of the collision-word incidence construction

Locked source: arXiv:2408.07818v3, Definitions 3.1 and 3.7--3.9,
printed pages 25--28. Instantiate the actual raw incidence constructor
with the original sorted strictly-past physical-pair word. Its C-atoms
are equivalent to the original actual collision occurrences before the
query, with exact time and intrinsic unordered-pair readers.

All original physical particles remain, including isolated particles.
Zero-time collisions are retained when the query is positive; a terminal
collision is not processed by this strict word. No collision count bound,
governing rule, layer assignment, line-path certificate, original closed
reduction, global maximal-piece bijection or event-code measurability
is supplied or claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.RegularTrajectoryOn

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
  {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon gamma query)

/-- The constructed line carrier is labeled by its SAME original physical
particle, through the explicit constructor naming equivalence. -/
def strictPastCollisionWordLineLabeling :
    NormalizedLineLabeling
      (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) :=
  (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs).symm

/-- The constructed atom's clock is the literal original sorted event time. -/
def strictPastCollisionWordAtomTime
    (atom : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Atom) :
    ℝ≥0 :=
  regular.strictPastCollisionTime
    (Fin.cast regular.strictPastCollisionOrderedPairs_length
      ((physicalCollisionWordAtomEquivIdentity regular.strictPastCollisionOrderedPairs).symm atom))

/-- The exact constructor naming and actual event enumeration compose to
a collision equivalence; no arbitrary equal-cardinality map is chosen. -/
def strictPastCollisionWordAtomOccurrenceEquiv :
    (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).CollisionAtom ≃
      {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} :=
  (Equiv.subtypeUnivEquiv
    (physicalCollisionWordRawIncidence_isCMolecule regular.strictPastCollisionOrderedPairs)).trans
      ((physicalCollisionWordAtomEquivIdentity regular.strictPastCollisionOrderedPairs).symm.trans
        ((finCongr regular.strictPastCollisionOrderedPairs_length).trans
          regular.strictPastCollisionOccurrenceEquiv))

/-- No physical label changes when a particle is named as a constructed line. -/
theorem strictPastCollisionWordLineLabeling_naming (particle : Fin N) :
    regular.strictPastCollisionWordLineLabeling
        (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs particle) =
      particle :=
  (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs).symm_apply_apply _

/-- Constructed event clocks retain original distinct chronological identities. -/
theorem strictPastCollisionWordAtomTime_injective :
    Function.Injective regular.strictPastCollisionWordAtomTime := by
  intro first second equal
  apply (physicalCollisionWordAtomEquivIdentity regular.strictPastCollisionOrderedPairs).symm.injective
  apply (finCongr regular.strictPastCollisionOrderedPairs_length).injective
  exact regular.strictPastCollisionTime.injective equal

/-- Every constructed atom is a genuine actual collision before the query. -/
theorem strictPastCollisionWordAtomTime_spec
    (atom : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Atom) :
    CollisionAt epsilon gamma (regular.strictPastCollisionWordAtomTime atom) ∧
      regular.strictPastCollisionWordAtomTime atom < query :=
  regular.strictPastCollisionTime_spec _

/-- Forward correspondence preserves the literal original event clock. -/
theorem strictPastCollisionWordAtomOccurrenceEquiv_time
    (atom : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).CollisionAtom) :
    (regular.strictPastCollisionWordAtomOccurrenceEquiv atom).1.time =
      regular.strictPastCollisionWordAtomTime atom.1 := rfl

/-- Inverse correspondence recovers the very same original collision time. -/
theorem strictPastCollisionWordAtomOccurrenceEquiv_symm_time
    (event : {event : CollisionOccurrenceOn epsilon gamma query // event.time < query}) :
    regular.strictPastCollisionWordAtomTime
        (regular.strictPastCollisionWordAtomOccurrenceEquiv.symm event).1 =
      event.1.time :=
  congrArg (fun occurrence : {event : CollisionOccurrenceOn epsilon gamma query //
    event.time < query} => occurrence.1.time)
    (regular.strictPastCollisionWordAtomOccurrenceEquiv.apply_symm_apply event)

/-- The intrinsic actual event pair is exactly the two physical owners
of the constructed bottom ports at that SAME atom. This equality forgets
only the arbitrary ordered-pair orientation, not the event identity. -/
theorem strictPastCollisionWordAtomOccurrenceEquiv_particlePair
    (atom : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).CollisionAtom) :
    let word := regular.strictPastCollisionOrderedPairs
    let incidence := physicalCollisionWordRawIncidence word
    let index := (physicalCollisionWordAtomEquivIdentity word).symm atom.1
    Sym2.mk
        (regular.strictPastCollisionWordLineLabeling
          (incidence.lineOfEdge (incidence.portEdge
            (physicalCollisionWordPortEquivIdentity word (index, false, .bottom)))))
        (regular.strictPastCollisionWordLineLabeling
          (incidence.lineOfEdge (incidence.portEdge
            (physicalCollisionWordPortEquivIdentity word (index, true, .bottom))))) =
      (regular.strictPastCollisionWordAtomOccurrenceEquiv atom).1.particlePair := by
  dsimp only
  rw [physicalCollisionWordRawIncidence_port_owner,
    physicalCollisionWordRawIncidence_port_owner,
    regular.strictPastCollisionWordLineLabeling_naming,
    regular.strictPastCollisionWordLineLabeling_naming]
  change Sym2.mk
      (regular.strictPastCollisionOrderedPairs.get
        ((physicalCollisionWordAtomEquivIdentity regular.strictPastCollisionOrderedPairs).symm
          atom.1)).1.1
      (regular.strictPastCollisionOrderedPairs.get
        ((physicalCollisionWordAtomEquivIdentity regular.strictPastCollisionOrderedPairs).symm
          atom.1)).1.2 = _
  rw [regular.strictPastCollisionOrderedPairs_get]
  exact (regular.strictPastCollisionOrderedPair_particlePair _).symm

end

end Boltzmann.HardSphere.RegularTrajectoryOn
