module

public import Boltzmann.Molecule.Section15PhysicalNoTwo
public import Boltzmann.Molecule.Governing

/-!
# Pointwise NoTwo on the same prescribed terminal history

Source: arXiv:2408.07818v3, Proposition 10.4(2), Definition 3.8 and
Section 15. The existing two-contact Euclidean theorem and the actual
incoming collision jump exclude two distinct maximal free-flight pieces
joining two C-events. This version uses the original prescribed terminal,
not a different associated horizon or a reversed physical trajectory.

The actual prescribed reduction supplies the event incidences, admissible
trajectory, strict event order and closed terminal carrier. Neither an
almost-everywhere specialization nor an assumed NoTwo condition is used.
This proves no source realization, fullness, native connectedness or
ordering of arbitrary all-edge inputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere Set
open scoped NNReal Topology
noncomputable section

/-- Two original bonds between the same C-events represent the same
maximal segment on the actual prescribed trajectory and terminal. -/
theorem PrescribedTopologicalReduction.section15PhysicalNoTwo_parentVia
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : PrescribedTopologicalReduction data epsilon gamma tau terminal)
    {parent child : data.incidence.Atom} {e f : data.incidence.Edge}
    (parentC : data.incidence.atomKind parent = .C)
    (childC : data.incidence.atomKind child = .C)
    (he : data.incidence.ParentVia e parent child)
    (hf : data.incidence.ParentVia f parent child) :
    data.incidence.SameMaximalOvSegment e f := by
  by_contra different
  let first := data.incidence.maximalOvSegmentOf e
  let second := data.incidence.maximalOvSegmentOf f
  have segmentsDifferent : first ≠ second := by
    intro equal
    exact different ((data.incidence.maximalOvSegmentEdges_eq_iff e f).mp
      (congrArg Subtype.val equal))
  have firstStart := reduction.collision_incidence ⟨child, childC⟩ first .top
    ⟨e, data.incidence.mem_maximalOvSegmentOf e, he.2.2⟩
  have secondStart := reduction.collision_incidence ⟨child, childC⟩ second .top
    ⟨f, data.incidence.mem_maximalOvSegmentOf f, hf.2.2⟩
  have firstEnd := reduction.collision_incidence ⟨parent, parentC⟩ first .bottom
    ⟨e, data.incidence.mem_maximalOvSegmentOf e, he.2.1⟩
  have secondEnd := reduction.collision_incidence ⟨parent, parentC⟩ second .bottom
    ⟨f, data.incidence.mem_maximalOvSegmentOf f, hf.2.1⟩
  dsimp only [TrajectoryLinearPiece.TouchesCollisionOnSide] at firstStart secondStart firstEnd secondEnd
  rw [← reduction.events.collision_time ⟨child, childC⟩] at firstStart secondStart
  rw [← reduction.events.collision_time ⟨parent, parentC⟩] at firstEnd secondEnd
  have particlesDifferent : (reduction.segmentPieceEquiv first).1.particle ≠
      (reduction.segmentPieceEquiv second).1.particle := by
    intro equal
    apply segmentsDifferent
    apply reduction.segmentPieceEquiv.injective
    exact maximalTrajectoryLinearPiece_eq_of_approaches_top _ _ equal
      firstStart.1 secondStart.1
  have oriented {time : ℝ≥0}
      (firstPart : ParticleParticipatesInCollisionAt epsilon gamma time
        (reduction.segmentPieceEquiv first).1.particle)
      (secondPart : ParticleParticipatesInCollisionAt epsilon gamma time
        (reduction.segmentPieceEquiv second).1.particle) :
      ∃ normal : Boltzmann.Velocity d, CollisionAtPair epsilon gamma time
        (reduction.segmentPieceEquiv first).1.particle
        (reduction.segmentPieceEquiv second).1.particle normal := by
    obtain ⟨_, normal, collision⟩ := firstPart
    obtain ⟨_, _, collision'⟩ := secondPart
    rcases collision.eq_or_swap collision' with same | swapped
    · exact (particlesDifferent same.1).elim
    · exact ⟨normal, swapped.2 ▸ collision⟩
  obtain ⟨normalEarly, earlyCollision⟩ := oriented firstStart.2 secondStart.2
  obtain ⟨normalLate, lateCollision⟩ := oriented firstEnd.2 secondEnd.2
  have admissible : AdmissibleTrajectoryOn epsilon gamma (Icc 0 terminal) :=
    reduction.trajectoryAdmissible
  have horizon := (reduction.eventTime_mem_prefix parent).2
  have ordered := reduction.parent_time_order ⟨e, he⟩
  obtain ⟨_, v, _, w, _, firstVelocity, _, secondVelocity, velocities, _, _⟩ :=
    maximalTrajectoryLinearPieces_persistent_contact_of_two_contacts
      reduction.dimension_at_least_two reduction.epsilon_pos admissible
      (reduction.segmentPieceEquiv first) (reduction.segmentPieceEquiv second)
      firstStart.1 secondStart.1 firstEnd.1 secondEnd.1 ordered horizon
      earlyCollision.precollisional.2.1 lateCollision.precollisional
  have firstCarrier := maximalTrajectoryLinearPiece_Ioo_subset_times_of_approaches
    (reduction.segmentPieceEquiv first) firstStart.1 firstEnd.1 ordered
  have secondCarrier := maximalTrajectoryLinearPiece_Ioo_subset_times_of_approaches
    (reduction.segmentPieceEquiv second) secondStart.1 secondEnd.1 ordered
  have closureEnd : reduction.events.eventTime parent ∈
      closure (Ioo (reduction.events.eventTime child) (reduction.events.eventTime parent)) := by
    rw [closure_Ioo ordered.ne]
    exact ⟨ordered.le, le_rfl⟩
  have leftWindow : Ioo (reduction.events.eventTime child) (reduction.events.eventTime parent) ⊆
      Icc 0 terminal ∩ Iic (reduction.events.eventTime parent) := by
    intro time member
    exact ⟨⟨zero_le, member.2.le.trans horizon⟩, member.2.le⟩
  have firstAtEnd : trajectoryVelocity gamma (reduction.segmentPieceEquiv first).1.particle
      (reduction.events.eventTime parent) = v :=
    ((admissible.velocityLeftContinuous _ _ ⟨zero_le, horizon⟩).mono
      leftWindow).eq_const_of_mem_closure closureEnd (firstVelocity.mono firstCarrier)
  have secondAtEnd : trajectoryVelocity gamma (reduction.segmentPieceEquiv second).1.particle
      (reduction.events.eventTime parent) = w :=
    ((admissible.velocityLeftContinuous _ _ ⟨zero_le, horizon⟩).mono
      leftWindow).eq_const_of_mem_closure closureEnd (secondVelocity.mono secondCarrier)
  have strict := collisionCoefficient_lt_zero_of_collisionAtPair_of_admissibleOn
    admissible horizon lateCollision
  change collisionCoefficient
    (trajectoryVelocity gamma (reduction.segmentPieceEquiv first).1.particle
      (reduction.events.eventTime parent))
    (trajectoryVelocity gamma (reduction.segmentPieceEquiv second).1.particle
      (reduction.events.eventTime parent)) normalLate < 0 at strict
  simp [firstAtEnd, secondAtEnd, velocities, collisionCoefficient] at strict

/-- The genuine original prescribed C-reduction itself supplies NoTwo,
without an extra structural or almost-everywhere hypothesis. -/
theorem PrescribedTopologicalReduction.section15PhysicalNoTwo
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : PrescribedTopologicalReduction data epsilon gamma tau terminal)
    (allC : data.incidence.IsCMolecule) :
    data.incidence.NoTwoOvSegments := by
  intro a b different e f hae hbe haf hbf
  have path := reduction.moleculeWellFormed.linePathWellFormed
  rcases data.incidence.section15PhysicalNoTwo_parentVia_or_swap path allC different hae hbe
      with he | he <;>
    rcases data.incidence.section15PhysicalNoTwo_parentVia_or_swap path allC different haf hbf
      with hf | hf
  · exact reduction.section15PhysicalNoTwo_parentVia (allC a) (allC b) he hf
  · exact (lt_asymm (reduction.parent_time_order ⟨e, he⟩)
      (reduction.parent_time_order ⟨f, hf⟩)).elim
  · exact (lt_asymm (reduction.parent_time_order ⟨e, he⟩)
      (reduction.parent_time_order ⟨f, hf⟩)).elim
  · exact reduction.section15PhysicalNoTwo_parentVia (allC b) (allC a) he hf

end
end Boltzmann.Molecule
