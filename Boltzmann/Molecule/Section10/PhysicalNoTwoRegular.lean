module

public import Boltzmann.Molecule.Section10.PhysicalNoTwoIncidence
public import Boltzmann.Molecule.Section10.SegmentEventTimes

/-!
# No repeated intersection for a regular realized molecule

Proposition 10.4(2), printed pages 96--97 of the locked paper, follows for
every genuine associated reduction whose actual Definition 7.3 coordinates
are regular. Original maximal ov-segments and their literal incident atom
sets are retained. Their event times are separated by the already required
strict parent-time law, even when other disjoint events are simultaneous.

Two distinct segments incident to two distinct atoms would have distinct
physical particles and share the entire intervening open time interval.
Their two genuine contacts force zero incoming relative velocity at the later
atom, contradicting its derived strict regular contact sign. This uses
Euclidean free flight, as specified by footnote 11. No overlap surjectivity,
global event-time injectivity, or no-repeat assumption is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The literal cutting carrier of a maximal segment is exactly its
side-independent original atom incidence. -/
theorem RawIncidence.incidentAt_maximalOvSegmentOf_iff_mem_segmentAtoms
    (M : RawIncidence) (edge : M.Edge) (atom : M.Atom) :
    (M.maximalOvSegmentOf edge).IncidentAt atom ↔ atom ∈ M.segmentAtoms edge := by
  constructor
  · rintro ⟨side, member, hmember, incident⟩
    obtain ⟨port, hpa, _, hpe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp incident
    refine (M.mem_segmentAtoms _ _).mpr ⟨port, hpa, ?_⟩
    rw [hpe]
    exact (M.mem_maximalOvSegmentEdges _ _).mp hmember
  · intro member
    obtain ⟨port, hpa, hsame⟩ := (M.mem_segmentAtoms _ _).mp member
    exact ⟨M.portSide port, M.portEdge port,
      (M.mem_maximalOvSegmentEdges _ _).mpr hsame,
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, hpa, rfl, rfl⟩⟩

namespace AssociatedTopologicalReduction

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}
  (r : AssociatedTopologicalReduction data epsilon gamma tau)

private theorem segments_eq_of_regular_two_ordered_incidents
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {first second : data.incidence.MaximalOvSegment}
    {earlier later : data.incidence.Atom}
    (hfirstEarlier : first.IncidentAt earlier)
    (hfirstLater : first.IncidentAt later)
    (hsecondEarlier : second.IncidentAt earlier)
    (hsecondLater : second.IncidentAt later)
    (ordered : r.events.eventTime earlier < r.events.eventTime later)
    (regularLater : (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
      (presentations later).definition73RegularContactStateSet epsilon) :
    first = second := by
  by_contra distinct
  have firstEarlier := r.section10_eventTime_mem_closure_of_incident hfirstEarlier
  have firstLater := r.section10_eventTime_mem_closure_of_incident hfirstLater
  have secondEarlier := r.section10_eventTime_mem_closure_of_incident hsecondEarlier
  have secondLater := r.section10_eventTime_mem_closure_of_incident hsecondLater
  have particles : (r.segmentPieceEquiv first).1.particle ≠
      (r.segmentPieceEquiv second).1.particle := by
    intro same
    obtain ⟨middle, hmiddle⟩ := exists_between ordered
    have firstMember := section10_Ioo_subset_of_mem_closure_ordConnected
      (r.segmentPieceEquiv first).1.ordConnected firstEarlier firstLater hmiddle
    have secondMember := section10_Ioo_subset_of_mem_closure_ordConnected
      (r.segmentPieceEquiv second).1.ordConnected secondEarlier secondLater hmiddle
    exact distinct (r.segmentPieceEquiv.injective
      (maximalTrajectoryLinearPiece_eq_of_mem (r.segmentPieceEquiv first)
        (r.segmentPieceEquiv second) same firstMember secondMember))
  obtain ⟨firstNormal, firstContact⟩ :=
    r.section10_exists_precollisionalAt_of_incident hfirstEarlier hsecondEarlier particles
  obtain ⟨secondNormal, secondContact⟩ :=
    r.section10_exists_precollisionalAt_of_incident hfirstLater hsecondLater particles
  have scalarZero := maximalTrajectoryLinearPieces_contactScalar_zero_of_two_closure_contacts
    r.dimension_at_least_two r.epsilon_pos r.trajectoryAdmissible
    (r.segmentPieceEquiv first) (r.segmentPieceEquiv second)
    firstEarlier firstLater secondEarlier secondLater ordered
    (r.section10_eventTime_le_horizon later) firstContact.2.1 secondContact
  exact (ne_of_lt (r.section10_contactScalar_neg_of_regular_incident
    (presentations later) regularLater hfirstLater hsecondLater particles)) scalarZero

/-- Proposition 10.4(2) for an actual regular realization: two distinct
original atoms cannot belong to two distinct maximal ov-segments. The only
regularity input is the existing Definition 7.3 regular contact condition on
the actual reduction's own coordinates. -/
theorem noTwoOvSegments_of_regularContact
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom : data.incidence.Atom,
      (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) :
    data.incidence.NoTwoOvSegments := by
  intro a b distinct first second firstA firstB secondA secondB
  have firstIncidentA :=
    (data.incidence.incidentAt_maximalOvSegmentOf_iff_mem_segmentAtoms first a).mpr firstA
  have firstIncidentB :=
    (data.incidence.incidentAt_maximalOvSegmentOf_iff_mem_segmentAtoms first b).mpr firstB
  have secondIncidentA :=
    (data.incidence.incidentAt_maximalOvSegmentOf_iff_mem_segmentAtoms second a).mpr secondA
  have secondIncidentB :=
    (data.incidence.incidentAt_maximalOvSegmentOf_iff_mem_segmentAtoms second b).mpr secondB
  have differentTimes : r.events.eventTime a ≠ r.events.eventTime b := by
    intro same
    exact distinct (r.eventTime_injOn_segmentAtoms first firstA firstB same)
  have segments : data.incidence.maximalOvSegmentOf first =
      data.incidence.maximalOvSegmentOf second := by
    rcases lt_or_gt_of_ne differentTimes with before | after
    · exact r.segments_eq_of_regular_two_ordered_incidents presentations
        firstIncidentA firstIncidentB secondIncidentA secondIncidentB before (regular b)
    · exact r.segments_eq_of_regular_two_ordered_incidents presentations
        firstIncidentB firstIncidentA secondIncidentB secondIncidentA after (regular a)
  exact (data.incidence.maximalOvSegmentEdges_eq_iff first second).mp
    (congrArg Subtype.val segments)

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule
