module

public import Boltzmann.HardSphere.GeneralProjectedComponentWordEdges
public import Boltzmann.HardSphere.Definition514AssociatedForwardEvents

/-!
# Actual atoms of independently enumerated general projected collision words

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.8, the final
all-O-deletion paragraph of Definition 3.17, and Definition 5.14.

The actual projected and ambient strict collision-word atom carriers are
identified through the EXISTING component collision-occurrence equivalence.
Its ambient target is restricted to the original component's actual
collision times, not to a replacement oracle view or a proposed BASE
restriction. The original query cutoff is strict on both carriers.

The readers retain the literal event time and unordered pair of physical
participants. The two ordered-pair witnesses may differ by a swap. Exact
time injectivity identifies the atom map with the SAME already constructed
per-particle touch OrderIso, without any atom/edge alignment premise.

This packet does not construct a port equivalence, a layered molecule
isomorphism, a ComponentRestriction realization, or semantic local-oracle
acceptance. The general-prescription component trajectory is the actual
projection of the supplied certificate; its governing rule remains the
global-history pullback. Empty words and query-time collisions require no
additional assumptions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

private def rawWordAtomOccurrenceEquiv
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N}
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon trajectory query) :
    (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Atom ≃
      {event : CollisionOccurrenceOn epsilon trajectory query // event.time < query} :=
  (Equiv.subtypeUnivEquiv
    (physicalCollisionWordRawIncidence_isCMolecule regular.strictPastCollisionOrderedPairs)).symm.trans
      regular.strictPastCollisionWordAtomOccurrenceEquiv

private theorem rawWordAtomOccurrenceEquiv_time
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N}
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon trajectory query)
    (atom : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Atom) :
    (rawWordAtomOccurrenceEquiv regular atom).1.time =
      regular.strictPastCollisionWordAtomTime atom := rfl

private theorem rawWordAtomOccurrenceEquiv_symm_time
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N}
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon trajectory query)
    (event : {event : CollisionOccurrenceOn epsilon trajectory query // event.time < query}) :
    regular.strictPastCollisionWordAtomTime
      ((rawWordAtomOccurrenceEquiv regular).symm event) = event.1.time :=
  congrArg (fun occurrence :
    {event : CollisionOccurrenceOn epsilon trajectory query // event.time < query} =>
      occurrence.1.time) ((rawWordAtomOccurrenceEquiv regular).apply_symm_apply event)

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (generalMoleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    {query : ℝ≥0}

private def projectedStrictOccurrenceEquiv :
    {event : CollisionOccurrenceOn epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part componentLabels
        certificate.trajectory) query // event.time < query} ≃
    {event : {event : CollisionOccurrenceOn epsilon certificate.trajectory query //
      event.time < query} // event.1.time ∈
        definition514ComponentCollisionTimes M Hprev epsilon ambientLabels
          certificate.trajectory part} := by
  let occurrenceEquiv := definition514AssociatedProjectedCollisionOccurrenceEquiv M Hprev
    ambientLabels part componentLabels certificate.trajectory query
    (admissibleTrajectoryOn_of_admissibleTrajectory certificate.admissible
      certificate.freeFlightTrajectory (Set.Icc 0 query))
  refine {
    toFun := fun event => ⟨⟨(occurrenceEquiv event.1).1, ?_⟩,
      (occurrenceEquiv event.1).2⟩
    invFun := fun event => ⟨occurrenceEquiv.symm ⟨event.1.1, event.2⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · change event.1.time < query
    exact event.2
  · change event.1.1.time < query
    exact event.1.2
  · intro event
    apply Subtype.ext
    exact occurrenceEquiv.symm_apply_apply event.1
  · intro event
    apply Subtype.ext
    apply Subtype.ext
    rfl

private theorem projectedStrictOccurrenceEquiv_time
    (event : {event : CollisionOccurrenceOn epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part componentLabels
        certificate.trajectory) query // event.time < query}) :
    (projectedStrictOccurrenceEquiv M Hprev context ambientLabels z0 certificate part
      componentLabels event).1.1.time = event.1.time := rfl

variable (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

local notation "Projected" => definition514GeneralProjectedComponent_regularTrajectoryOn M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "LocalWord" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Projected
local notation "AmbientWord" => regular.strictPastCollisionOrderedPairs
local notation "Embedding" => definition514ComponentIndexEmbedding M Hprev ambientLabels
  part componentLabels

/-- Exact raw-atom equivalence through the existing actual component
occurrence equivalence, restricted to the SAME strict query window. -/
def definition514GeneralProjectedComponentWordAtomEquiv :
    (physicalCollisionWordRawIncidence LocalWord).Atom ≃
      {atom : (physicalCollisionWordRawIncidence AmbientWord).Atom //
        regular.strictPastCollisionWordAtomTime atom ∈
          definition514ComponentCollisionTimes M Hprev epsilon ambientLabels
            certificate.trajectory part} :=
  (rawWordAtomOccurrenceEquiv Projected).trans
    ((projectedStrictOccurrenceEquiv M Hprev context ambientLabels z0 certificate part
      componentLabels).trans
      ((rawWordAtomOccurrenceEquiv regular).symm.subtypeEquiv (by
        intro event
        rw [rawWordAtomOccurrenceEquiv_symm_time])))

local notation "AtomEquiv" => definition514GeneralProjectedComponentWordAtomEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular

/-- The mapped atom has exactly the original physical collision time. -/
theorem definition514GeneralProjectedComponentWordAtomEquiv_time
    (atom : (physicalCollisionWordRawIncidence LocalWord).Atom) :
    regular.strictPastCollisionWordAtomTime ((AtomEquiv) atom).1 =
      (Projected).strictPastCollisionWordAtomTime atom :=
  (rawWordAtomOccurrenceEquiv_symm_time regular _).trans
    ((projectedStrictOccurrenceEquiv_time M Hprev context ambientLabels z0 certificate part
      componentLabels _).trans (rawWordAtomOccurrenceEquiv_time Projected atom))

/-- The two actual physical participants are preserved as an unordered
pair. This does not assume that independent ordered witnesses choose the
same first/second Boolean slots. -/
theorem definition514GeneralProjectedComponentWordAtomEquiv_particlePair
    (atom : (physicalCollisionWordRawIncidence LocalWord).Atom) :
    let localEvent := (physicalCollisionWordAtomEquivIdentity LocalWord).symm atom
    let ambientEvent := (physicalCollisionWordAtomEquivIdentity AmbientWord).symm
      ((AtomEquiv) atom).1
    Sym2.mk (physicalCollisionWordParticipant AmbientWord ambientEvent false)
        (physicalCollisionWordParticipant AmbientWord ambientEvent true) =
      Sym2.map Embedding
        (Sym2.mk (physicalCollisionWordParticipant LocalWord localEvent false)
          (physicalCollisionWordParticipant LocalWord localEvent true)) := by
  dsimp only
  let localIndex := Fin.cast (Projected).strictPastCollisionOrderedPairs_length
    ((physicalCollisionWordAtomEquivIdentity LocalWord).symm atom)
  let ambientIndex := Fin.cast regular.strictPastCollisionOrderedPairs_length
    ((physicalCollisionWordAtomEquivIdentity AmbientWord).symm ((AtomEquiv) atom).1)
  obtain ⟨localNormal, localCollision⟩ := (Projected).strictPastCollisionOrderedPair_collision
    localIndex
  obtain ⟨transportedNormal, transported⟩ :=
    (definition514GenericProjectedComponentExistsCollisionAtPair_iff M Hprev ambientLabels
      certificate part componentLabels ((Projected).strictPastCollisionTime localIndex)
      ((Projected).strictPastCollisionOrderedPair localIndex).1.1
      ((Projected).strictPastCollisionOrderedPair localIndex).1.2
      localCollision.discontinuities.distinct).mp ⟨localNormal, localCollision⟩
  have timeEq : regular.strictPastCollisionTime ambientIndex =
      (Projected).strictPastCollisionTime localIndex :=
    definition514GeneralProjectedComponentWordAtomEquiv_time M Hprev context ambientLabels
      z0 certificate part componentLabels regular atom
  obtain ⟨ambientNormal, ambientCollision⟩ := regular.strictPastCollisionOrderedPair_collision
    ambientIndex
  have atAmbientTime : CollisionAtPair epsilon certificate.trajectory
      (regular.strictPastCollisionTime ambientIndex)
      ((Embedding) ((Projected).strictPastCollisionOrderedPair localIndex).1.1)
      ((Embedding) ((Projected).strictPastCollisionOrderedPair localIndex).1.2)
      transportedNormal := by
    rw [timeEq]
    exact transported
  simp only [physicalCollisionWordParticipant,
    RegularTrajectoryOn.strictPastCollisionOrderedPairs_get, Sym2.map_mk]
  exact Sym2.eq_iff.mpr (ambientCollision.eq_or_swap atAmbientTime)

/-- At EVERY touching event, the complete raw atom map agrees with the
SAME previously proved particle-touch OrderIso. Equality follows from the
literal clocks, not from an assumed edge/atom alignment. -/
theorem definition514GeneralProjectedComponentWordAtomEquiv_touch
    (particle : Fin (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (event : {event : Fin (LocalWord).length //
      event ∈ physicalCollisionWordTouches LocalWord particle}) :
    ((AtomEquiv) (physicalCollisionWordAtomEquivIdentity LocalWord event.1)).1 =
      physicalCollisionWordAtomEquivIdentity AmbientWord
        (definition514GeneralProjectedComponentWordTouchOrderIso M Hprev context ambientLabels
          z0 certificate part componentLabels regular particle event).1 := by
  apply regular.strictPastCollisionWordAtomTime_injective
  rw [definition514GeneralProjectedComponentWordAtomEquiv_time]
  simpa only [RegularTrajectoryOn.strictPastCollisionWordAtomTime,
    Equiv.symm_apply_apply] using
    (definition514GeneralProjectedComponentWordTouchOrderIso_time M Hprev context ambientLabels
      z0 certificate part componentLabels regular particle event).symm

end

end Boltzmann.HardSphere
