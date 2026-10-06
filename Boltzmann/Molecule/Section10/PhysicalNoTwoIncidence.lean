module

public import Boltzmann.Molecule.AssociatedReductionRegularityNongrazing
public import Boltzmann.Molecule.Section10.PhysicalNoTwoGeometry

/-!
# Actual incidence and regular contact readers for Proposition 10.4(2)

Both collision and selected overlap incidences give closure membership of
the represented maximal free-flight carrier. Two distinct incident physical
particles give the actual event's ordered pre-collisional contact, even when
the two incidences have different molecular sides. Regularity in the existing
Definition 7.3 coordinates supplies the strictly negative physical contact
scalar. The overlap argument uses only membership in its represented unordered
pair; the overlap embedding is never treated as a surjection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

namespace AssociatedTopologicalReduction

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}
  (r : AssociatedTopologicalReduction data epsilon gamma tau)

/-- Every actual event lies in the associated local horizon. -/
theorem section10_eventTime_le_horizon (atom : data.incidence.Atom) :
    r.events.eventTime atom ≤ associatedTransportTime data tau := by
  cases hkind : data.incidence.atomKind atom with
  | C =>
    rw [r.events.collision_time ⟨atom, hkind⟩]
    exact (r.events.collisionEquiv ⟨atom, hkind⟩).time_mem_window.2
  | O =>
    rw [r.events.overlap_time ⟨atom, hkind⟩]
    exact (r.events.overlapEmbedding ⟨atom, hkind⟩).time_mem_window.2

/-- Either side of a genuine molecular incidence puts its actual event
time in the closure of the represented free-flight carrier. -/
theorem section10_eventTime_mem_closure_of_incident
    {atom : data.incidence.Atom} {segment : data.incidence.MaximalOvSegment}
    (incident : segment.IncidentAt atom) :
    r.events.eventTime atom ∈ closure (r.segmentPieceEquiv segment).1.times := by
  obtain ⟨side, hside⟩ := incident
  cases hkind : data.incidence.atomKind atom with
  | C =>
    rw [r.events.collision_time ⟨atom, hkind⟩]
    exact (r.collision_incidence ⟨atom, hkind⟩ segment side hside).1.mem_closure
  | O =>
    rw [r.events.overlap_time ⟨atom, hkind⟩]
    exact (r.overlap_incidence ⟨atom, hkind⟩ segment side hside).1.mem_closure

private theorem exists_collisionAtPair_of_incident
    {atom : data.incidence.Atom} (hkind : data.incidence.atomKind atom = .C)
    {first second : data.incidence.MaximalOvSegment}
    (hfirst : first.IncidentAt atom) (hsecond : second.IncidentAt atom)
    (hparticles : (r.segmentPieceEquiv first).1.particle ≠
      (r.segmentPieceEquiv second).1.particle) :
    ∃ normal : Boltzmann.Velocity d,
      CollisionAtPair epsilon gamma (r.events.eventTime atom)
        (r.segmentPieceEquiv first).1.particle
        (r.segmentPieceEquiv second).1.particle normal := by
  obtain ⟨firstSide, firstIncident⟩ := hfirst
  obtain ⟨secondSide, secondIncident⟩ := hsecond
  have firstParticipation :=
    (r.collision_incidence ⟨atom, hkind⟩ first firstSide firstIncident).2
  have secondParticipation :=
    (r.collision_incidence ⟨atom, hkind⟩ second secondSide secondIncident).2
  rw [← r.events.collision_time ⟨atom, hkind⟩] at firstParticipation secondParticipation
  obtain ⟨_, normal, firstCollision⟩ := firstParticipation
  obtain ⟨_, _, secondCollision⟩ := secondParticipation
  rcases firstCollision.eq_or_swap secondCollision with same | swapped
  · exact (hparticles same.1).elim
  · exact ⟨normal, by simpa only [swapped.2] using firstCollision⟩

private theorem particle_mem_overlap_pair_of_incident
    {atom : data.incidence.Atom} (hkind : data.incidence.atomKind atom = .O)
    {segment : data.incidence.MaximalOvSegment}
    (incident : segment.IncidentAt atom) :
    (r.segmentPieceEquiv segment).1.particle ∈
      (r.events.overlapEmbedding ⟨atom, hkind⟩).pair := by
  obtain ⟨side, hside⟩ := incident
  exact (r.overlap_incidence ⟨atom, hkind⟩ segment side hside).2

/-- Independently sided incidences of two distinct particles read the same
actual ordered pre-collisional event. -/
theorem section10_exists_precollisionalAt_of_incident
    {atom : data.incidence.Atom}
    {first second : data.incidence.MaximalOvSegment}
    (hfirst : first.IncidentAt atom) (hsecond : second.IncidentAt atom)
    (hparticles : (r.segmentPieceEquiv first).1.particle ≠
      (r.segmentPieceEquiv second).1.particle) :
    ∃ normal : Boltzmann.Velocity d,
      PrecollisionalAt epsilon gamma (r.events.eventTime atom)
        (r.segmentPieceEquiv first).1.particle
        (r.segmentPieceEquiv second).1.particle normal := by
  cases hkind : data.incidence.atomKind atom with
  | C =>
    obtain ⟨normal, collision⟩ :=
      r.exists_collisionAtPair_of_incident hkind hfirst hsecond hparticles
    exact ⟨normal, collision.precollisional⟩
  | O =>
    have firstMember := r.particle_mem_overlap_pair_of_incident hkind hfirst
    have secondMember := r.particle_mem_overlap_pair_of_incident hkind hsecond
    obtain ⟨i, j, normal, pair, overlap⟩ :=
      (r.events.overlapEmbedding ⟨atom, hkind⟩).overlapAtUnorderedPair
    rw [pair, Sym2.mem_iff] at firstMember secondMember
    rw [← r.events.overlap_time ⟨atom, hkind⟩] at overlap
    rcases firstMember with firstI | firstJ <;>
      rcases secondMember with secondI | secondJ
    · exact (hparticles (firstI.trans secondI.symm)).elim
    · exact ⟨normal, by simpa only [firstI, secondJ] using overlap.precollisional⟩
    · exact ⟨-normal, by simpa only [firstJ, secondI] using overlap.swap.precollisional⟩
    · exact (hparticles (firstJ.trans secondJ.symm)).elim

private theorem scalar_eq_of_pair_memberships
    (z : Boltzmann.Configuration d N) {i j a b : Fin N} (different : i ≠ j)
    (hi : i = a ∨ i = b) (hj : j = a ∨ j = b) :
    contactNormalVelocityScalar z i j = contactNormalVelocityScalar z a b := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact (different rfl).elim
  · rfl
  · exact contactNormalVelocityScalar_swap z _ _
  · exact (different rfl).elim

/-- Existing Definition 7.3 regularity gives strict physical incoming sign
for any two distinct represented particles incident at the original atom.
It supplies no additional nongrazing or no-repeat premise. -/
theorem section10_contactScalar_neg_of_regular_incident
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    (regular : (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
      presentation.definition73RegularContactStateSet epsilon)
    {first second : data.incidence.MaximalOvSegment}
    (hfirst : first.IncidentAt atom) (hsecond : second.IncidentAt atom)
    (hparticles : (r.segmentPieceEquiv first).1.particle ≠
      (r.segmentPieceEquiv second).1.particle) :
    contactNormalVelocityScalar (gamma (r.events.eventTime atom))
      (r.segmentPieceEquiv first).1.particle
      (r.segmentPieceEquiv second).1.particle < 0 := by
  have canonicalNegative :=
    (r.absoluteClock_incomingTime_iff_contactNormalVelocityScalar_neg presentation).mp regular.1
  cases hkind : data.incidence.atomKind atom with
  | C =>
    obtain ⟨_, collision⟩ :=
      r.exists_collisionAtPair_of_incident hkind hfirst hsecond hparticles
    obtain ⟨_, canonicalCollision⟩ :=
      r.exists_collisionAtPair_incomingPieceParticles presentation hkind
    rcases collision.eq_or_swap canonicalCollision with same | swapped
    · simpa only [same.1, same.2] using canonicalNegative
    · simpa only [swapped.1, swapped.2, contactNormalVelocityScalar_swap] using canonicalNegative
  | O =>
    have firstMember := r.particle_mem_overlap_pair_of_incident hkind hfirst
    have secondMember := r.particle_mem_overlap_pair_of_incident hkind hsecond
    have canonicalFirstMember := r.particle_mem_overlap_pair_of_incident hkind
      (segment := data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomFirst))
      ⟨.bottom, _, data.incidence.mem_maximalOvSegmentOf _,
        RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomFirst_mem⟩
    have canonicalSecondMember := r.particle_mem_overlap_pair_of_incident hkind
      (segment := data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomSecond))
      ⟨.bottom, _, data.incidence.mem_maximalOvSegmentOf _,
        RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomSecond_mem⟩
    obtain ⟨i, j, _, pair, _⟩ :=
      (r.events.overlapEmbedding ⟨atom, hkind⟩).overlapAtUnorderedPair
    rw [pair, Sym2.mem_iff] at firstMember secondMember canonicalFirstMember canonicalSecondMember
    have actualScalar := scalar_eq_of_pair_memberships
      (gamma (r.events.eventTime atom)) hparticles firstMember secondMember
    have canonicalScalar := scalar_eq_of_pair_memberships
      (gamma (r.events.eventTime atom))
      (r.incomingPieceParticles_ne_of_overlap presentation hkind)
      canonicalFirstMember canonicalSecondMember
    rw [actualScalar]
    rwa [canonicalScalar] at canonicalNegative

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule
