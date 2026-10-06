module

public import Boltzmann.HardSphere.AlexanderIncomingClosedPieceEquiv
public import Boltzmann.HardSphere.AlexanderIncomingSegmentEquiv
public import Boltzmann.HardSphere.AlexanderClosedIncomingEventEquiv

/-!
# Actual closed-event and maximal-piece realization of a prescribed prefix

The concrete prescribed physical rule has a proved finite collision set.
At any closed observation `T`, a later strict observation `S` retains
exactly those events. The constructed literal prefix at `S` supplies its
actual atom/event and incoming segment/piece equivalences. Genuine horizon
transport changes only relevance proofs and gives the ORIGINAL unfiltered
closed maximal-piece carrier at `T`, including terminal outgoing germs.

The capstone derives the later horizon, event gap, actual word, parse and
both equivalences. None is a replacement premise. Particle owners, incoming
values, initial anchors, temporal sides and actual collision participation
survive. This unlayered physical realization does not identify the printed
layered governing rule or assert a full Definition 3.8 TopologicalReduction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped NNReal

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

open Boltzmann.HardSphere Set

variable {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
  {d : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d data.incidence.lineCount ε}
  {Z : Boltzmann.Configuration d data.incidence.lineCount}
  (certificate : ModifiedDynamicsCertificate ε Pro Z)
  {T S : ℝ≥0} {word : List (AlexanderBackwardPair data.incidence.lineCount)}
  {completed : AtomSubmolecule data}
  (actual : ActualBackwardCollisionWord ε certificate.trajectory S word)
  (parsed : AlexanderPrescribedWordParse data labels word completed) (source : data.WellFormed)
  (after : T < S)
  (exactLaw : ∀ t : ℝ≥0, CollisionAt ε certificate.trajectory t → (t < S ↔ t ≤ T))

local notation "M" => incidence data completed
local notation "clock" => eventTime actual parsed source.parentAcyclic

include exactLaw in
private theorem noEvents_between :
    ∀ t ∈ Ioo T S, ¬ CollisionAt ε certificate.trajectory t := by
  intro t between collision
  exact (not_le_of_gt between.1) ((exactLaw t collision).mp between.2)

/-- Literal maximal ov-segments correspond to ALL original closed-horizon
maximal pieces, including closure-only outgoing pieces at a terminal event. -/
def closedSegmentPieceEquiv :
    (M).MaximalOvSegment ≃ MaximalTrajectoryLinearPiece certificate.trajectory T :=
  (incomingSegmentPieceEquiv certificate actual parsed source).trans
    (alexanderIncomingToClosedPieceEquiv certificate after (noEvents_between certificate exactLaw))

/-- The very same prefix atoms correspond to actual collisions at or before
the original observation, retaining rather than discarding a terminal event. -/
def closedEventEquiv : (M).Atom ≃ CollisionOccurrenceOn ε certificate.trajectory T :=
  (eventEquiv actual parsed source.parentAcyclic).trans
    (alexanderClosedIncomingEventEquiv exactLaw).symm

/-- The closed event equivalence fixes each original physical event time. -/
theorem closedEventEquiv_time (atom : (M).Atom) :
    (closedEventEquiv certificate actual parsed source exactLaw atom).time = clock atom := rfl

/-- The closed event map preserves the strict physical chronology of
every actual oriented parent bond of the literal source prefix. -/
theorem closedEventEquiv_parent_order {parent child : (M).Atom} (step : (M).Parent parent child) :
    (closedEventEquiv certificate actual parsed source exactLaw child).time <
      (closedEventEquiv certificate actual parsed source exactLaw parent).time :=
  eventTime_parent_order actual parsed source.parentAcyclic step

/-- Every literal member edge retains its actual particle, all temporal
ports and its initial anchor under the closed maximal-segment equivalence. -/
theorem closedSegmentPieceEquiv_realizes_of_mem (segment : (M).MaximalOvSegment)
    {edge : (M).Edge} (member : edge ∈ segment.1) :
    AlexanderEdgeFlight M labels clock edge
      (closedSegmentPieceEquiv certificate actual parsed source after exactLaw segment) :=
  incomingSegmentPieceEquiv_realizes_of_mem certificate actual parsed source segment member

/-- The closed segment/event maps realize the SAME real collision on the
SAME temporal side, with its actual physical participating label. -/
theorem closedSegmentPieceEquiv_collision_side (segment : (M).MaximalOvSegment)
    {atom : (M).Atom} {side : Side} (incident : segment.IncidentAtOnSide atom side) :
    (closedSegmentPieceEquiv certificate actual parsed source after exactLaw segment).1.ApproachesTimeFromSide
        side (closedEventEquiv certificate actual parsed source exactLaw atom).time ∧
      ParticleParticipatesInCollisionAt ε certificate.trajectory
        (closedEventEquiv certificate actual parsed source exactLaw atom).time
        (closedSegmentPieceEquiv certificate actual parsed source after exactLaw segment).1.particle :=
  incomingSegmentPieceEquiv_collision_side certificate actual parsed source segment incident

/-- Two represented segments of one literal line keep the same physical
particle, by the actual member-edge owner equalities, not a count argument. -/
theorem closedSegmentPieceEquiv_sameLine (first second : (M).MaximalOvSegment)
    (same : first.BelongToSameLine second) :
    (closedSegmentPieceEquiv certificate actual parsed source after exactLaw first).1.particle =
      (closedSegmentPieceEquiv certificate actual parsed source after exactLaw second).1.particle := by
  obtain ⟨firstEdge, firstMember, secondEdge, secondMember, sameOwner⟩ := same
  have firstOwner := (closedSegmentPieceEquiv_realizes_of_mem
    certificate actual parsed source after exactLaw first firstMember).1
  have secondOwner := (closedSegmentPieceEquiv_realizes_of_mem
    certificate actual parsed source after exactLaw second secondMember).1
  exact firstOwner.trans ((congrArg labels sameOwner).trans secondOwner.symm)

end Boltzmann.Molecule.AlexanderPrescribedPrefix

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.AlexanderPrescribedPrefix

/-- Every actual concrete prescribed certificate constructs an exact
unlayered CLOSED physical prefix at every observation. Actual finiteness,
the later horizon and gap, word, parse and both genuine equivalences are
derived, not assumed. This does not assert observation-compatible layers. -/
theorem ModifiedDynamicsCertificate.parsedPrescribed_exists_closedPhysicalPrefix
    {d : ℕ} {ε : ℝ} {data : MoleculeData}
    {labels : NormalizedLineLabeling data.incidence}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderPrescribedHistoryGoverningProperty data labels) Z)
    (source : data.WellFormed) (T : ℝ≥0) :
    ∃ (S : ℝ≥0) (word : List (AlexanderBackwardPair data.incidence.lineCount))
        (completed : AtomSubmolecule data)
        (actual : ActualBackwardCollisionWord ε certificate.trajectory S word)
        (parsed : AlexanderPrescribedWordParse data labels word completed)
        (segments : (incidence data completed).MaximalOvSegment ≃
          MaximalTrajectoryLinearPiece certificate.trajectory T)
        (events : (incidence data completed).Atom ≃ CollisionOccurrenceOn ε certificate.trajectory T),
      T < S ∧
      (∀ t : ℝ≥0, Boltzmann.HardSphere.CollisionAt ε certificate.trajectory t → (t < S ↔ t ≤ T)) ∧
      (∀ atom, (events atom).time = eventTime actual parsed source.parentAcyclic atom) ∧
      (∀ segment edge, edge ∈ segment.1 → AlexanderEdgeFlight (incidence data completed) labels
        (eventTime actual parsed source.parentAcyclic) edge (segments segment)) ∧
      (∀ segment atom side, segment.IncidentAtOnSide atom side →
        (segments segment).1.ApproachesTimeFromSide side (events atom).time ∧
        ParticleParticipatesInCollisionAt ε certificate.trajectory (events atom).time
          (segments segment).1.particle) ∧
      (∀ first second, first.BelongToSameLine second →
        (segments first).1.particle = (segments second).1.particle) ∧
      (∀ parent child, (incidence data completed).Parent parent child →
        (events child).time < (events parent).time) := by
  obtain ⟨S, after, exactLaw⟩ := alexander_exists_closedIncomingHorizon
    certificate.parsedPrescribedCollisionCount_le_without_exceptionalPremise.1 T
  obtain ⟨word, completed, actual, parsed⟩ := certificate.parsedPrescribed_exists_actualPrefix S
  refine ⟨S, word, completed, actual, parsed,
    closedSegmentPieceEquiv certificate actual parsed source after exactLaw,
    closedEventEquiv certificate actual parsed source exactLaw,
    after, exactLaw, closedEventEquiv_time certificate actual parsed source exactLaw, ?_, ?_, ?_, ?_⟩
  · intro segment edge member
    exact closedSegmentPieceEquiv_realizes_of_mem certificate actual parsed source after exactLaw segment member
  · intro segment atom side incident
    exact closedSegmentPieceEquiv_collision_side certificate actual parsed source after exactLaw segment incident
  · exact closedSegmentPieceEquiv_sameLine certificate actual parsed source after exactLaw
  · intro parent child step
    exact closedEventEquiv_parent_order certificate actual parsed source exactLaw step

end Boltzmann.HardSphere
