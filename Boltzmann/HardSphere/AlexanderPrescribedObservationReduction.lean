module

public import Boltzmann.HardSphere.AlexanderPrescribedObservationMolecule

/-!
# Constructed positive-band prescribed topological reductions

The observation-layer molecule uses the SAME closed event and maximal-piece
equivalences already constructed from the actual trajectory. This module
fills every field of the EXISTING `PrescribedTopologicalReduction`, including
actual oriented collision incidence, parent-time order and particle owners.
The original atom-core realization and unordered initial links are retained.

The final theorem derives its later horizon, actual word, parse, event map,
piece map, layers and full reduction from the concrete physical certificate.
The positive layer count, duration and literal closed terminal band remain
explicit. No zero-layer extension, uniqueness of layer/link choices or
equality with the printed governing rule is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped NNReal

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

open Boltzmann.HardSphere

variable {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
  {d : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d data.incidence.lineCount ε}
  {Z : Boltzmann.Configuration d data.incidence.lineCount}
  (certificate : ModifiedDynamicsCertificate ε Pro Z)
  {T S : ℝ≥0} {word : List (AlexanderBackwardPair data.incidence.lineCount)}
  {completed : AtomSubmolecule data}
  (actual : ActualBackwardCollisionWord ε certificate.trajectory S word)
  (parsed : AlexanderPrescribedWordParse data labels word completed) (source : data.WellFormed)
  (ell : ℕ) (positive : 1 ≤ ell) (tau : ℝ≥0)
  (exactLaw : ∀ t : ℝ≥0, CollisionAt ε certificate.trajectory t → (t < S ↔ t ≤ T))

local notation "M" => incidence data completed
local notation "clock" => eventTime actual parsed source.parentAcyclic
local notation "observed" => observationMolecule actual parsed source ell positive tau

/-- The existing atom/event structure on the observation molecule: the
C-event bijection is the SAME closed map, and the O-carrier is proved empty. -/
def observationEvents : PrescribedAtomEventCorrespondence observed ε certificate.trajectory T := by
  have allC : (M).IsCMolecule := observationMolecule_isCMolecule actual parsed source ell positive tau
  have noOverlap (atom : (M).OverlapAtom) : False := by
    have impossible := (allC atom.1).symm.trans atom.2
    cases impossible
  exact
    { eventTime := clock
      collisionEquiv := (Equiv.subtypeUnivEquiv allC).trans
        (closedEventEquiv certificate actual parsed source exactLaw)
      overlapEmbedding :=
        { toFun := fun atom => (noOverlap atom).elim
          inj' := fun first _ _ => (noOverlap first).elim }
      collision_time := fun _ => rfl
      overlap_time := fun atom => (noOverlap atom).elim }

/-- Observation completion does not change any actual collision time. -/
theorem observationEvents_time (atom : (M).Atom) :
    (observationEvents certificate actual parsed source ell positive tau exactLaw).eventTime atom =
      clock atom := rfl

/-- Every EXISTING positive-band reduction field is constructed from the
actual trajectory and explicit observation completion, not assumed. -/
def observationPrescribedReduction (after : T < S) (duration : 0 < tau)
    (band : InPrescribedLayerBand ell tau T) :
    PrescribedTopologicalReduction observed ε certificate.trajectory tau T where
  dimension_at_least_two := certificate.dimension_at_least_two
  firstLayer_eq_one := rfl
  epsilon_pos := certificate.diameter_positive
  tau_pos := duration
  terminal_in_band := band
  moleculeWellFormed := observationMoleculeWellFormed actual parsed source ell positive tau
  trajectoryAdmissible := admissibleTrajectoryOn_of_admissibleTrajectory certificate.admissible
    certificate.freeFlightTrajectory _
  segmentPieceEquiv := closedSegmentPieceEquiv certificate actual parsed source after exactLaw
  events := observationEvents certificate actual parsed source ell positive tau exactLaw
  collision_incidence := fun atom segment side incident =>
    closedSegmentPieceEquiv_collision_side certificate actual parsed source after exactLaw segment incident
  overlap_incidence := by
    intro atom segment side incident
    have allC := observationMolecule_isCMolecule actual parsed source ell positive tau atom.1
    have impossible := allC.symm.trans atom.2
    cases impossible
  parent_time_order := fun step => eventTime_parent_order actual parsed source.parentAcyclic step
  sameLine_sameParticle := closedSegmentPieceEquiv_sameLine certificate actual parsed source after exactLaw
  layer_time := observationMolecule_layer_time actual parsed source ell positive tau duration
    (fun atom => (exactLaw (clock atom) (eventTime_collision actual parsed source.parentAcyclic atom)).mp
      (eventTime_lt actual parsed source.parentAcyclic atom))

/-- The full reduction's segment map is literally the previously proved
closed-horizon equivalence; no piece or temporal germ is replaced. -/
theorem observationPrescribedReduction_segmentPiece (after : T < S) (duration : 0 < tau)
    (band : InPrescribedLayerBand ell tau T) (segment : (M).MaximalOvSegment) :
    (observationPrescribedReduction certificate actual parsed source ell positive tau exactLaw
      after duration band).segmentPieceEquiv segment =
        closedSegmentPieceEquiv certificate actual parsed source after exactLaw segment := rfl

end Boltzmann.Molecule.AlexanderPrescribedPrefix

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.AlexanderPrescribedPrefix

/-- The actual concrete prescribed dynamics constructs a complete existing
positive-band physical C-reduction and exact atom-submolecule realization.
No history parse, horizon gap, piece map, layer law or reduction certificate
is added as a premise. The literal positive-band domain is retained. -/
theorem ModifiedDynamicsCertificate.parsedPrescribed_exists_observationReduction
    {d : ℕ} {ε : ℝ} {data : MoleculeData}
    {labels : NormalizedLineLabeling data.incidence}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderPrescribedHistoryGoverningProperty data labels) Z)
    (source : data.WellFormed) (ell : ℕ) (positive : 1 ≤ ell)
    (tau T : ℝ≥0) (duration : 0 < tau) (band : InPrescribedLayerBand ell tau T) :
    ∃ (S : ℝ≥0) (word : List (AlexanderBackwardPair data.incidence.lineCount))
        (completed : AtomSubmolecule data)
        (actual : ActualBackwardCollisionWord ε certificate.trajectory S word)
        (parsed : AlexanderPrescribedWordParse data labels word completed),
      T < S ∧
      (observationMolecule actual parsed source ell positive tau).IsCMolecule ∧
      Nonempty (AtomSubmoleculeRealization data
        (observationMolecule actual parsed source ell positive tau) completed) ∧
      Nonempty (PrescribedTopologicalReduction
        (observationMolecule actual parsed source ell positive tau) ε certificate.trajectory tau T) := by
  obtain ⟨S, after, exactLaw⟩ := alexander_exists_closedIncomingHorizon
    certificate.parsedPrescribedCollisionCount_le_without_exceptionalPremise.1 T
  obtain ⟨word, completed, actual, parsed⟩ := certificate.parsedPrescribed_exists_actualPrefix S
  exact ⟨S, word, completed, actual, parsed, after,
    observationMolecule_isCMolecule actual parsed source ell positive tau,
    ⟨observationRealization actual parsed source ell positive tau⟩,
    ⟨observationPrescribedReduction certificate actual parsed source ell positive tau exactLaw
      after duration band⟩⟩

end Boltzmann.HardSphere
