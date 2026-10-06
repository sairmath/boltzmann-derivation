module

public import Boltzmann.Molecule.Section15PhysicalNoTwo
public import Boltzmann.Molecule.AssociatedTopologicalReduction

/-!
# Pointwise NoTwo on the original shifted associated-reduction support

Locked source: arXiv:2408.07818v3, Proposition 10.4(2), Definition 3.22,
equation (3.8), and Section 15. This is the same actual-contact/jump argument
as `Section15PhysicalNoTwo`, now on the literal associated horizon for any
positive lowest physical layer. The molecule, trajectory, original edge
identities and closed collision occurrences are unchanged. No layer-one
substitute, almost-everywhere specialization or combinatorial realization
claim occurs. A nonzero equation-(3.8) reduction indicator supplies exactly
the existing associated-reduction certificate used by the final wrapper.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Set
open scoped NNReal Topology

noncomputable section

private theorem no_two_contacts_with_later_collision
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {horizon earlier later : ℝ≥0}
    (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (admissible : AdmissibleTrajectoryOn epsilon gamma (Icc 0 horizon))
    (first second : MaximalTrajectoryLinearPiece gamma horizon)
    (firstStart : first.1.ApproachesTimeFromSide .top earlier)
    (secondStart : second.1.ApproachesTimeFromSide .top earlier)
    (firstEnd : first.1.ApproachesTimeFromSide .bottom later)
    (secondEnd : second.1.ApproachesTimeFromSide .bottom later)
    (ordered : earlier < later) (inHorizon : later ≤ horizon)
    {normalEarly normalLate : Boltzmann.Velocity d}
    (contact : ContactAtNormal epsilon
      (trajectoryPosition gamma first.1.particle earlier)
      (trajectoryPosition gamma second.1.particle earlier) normalEarly)
    (collision : CollisionAtPair epsilon gamma later first.1.particle second.1.particle
      normalLate) : False := by
  obtain ⟨_, v, _, w, _, firstVelocity, _, secondVelocity, velocities, _, _⟩ :=
    maximalTrajectoryLinearPieces_persistent_contact_of_two_contacts dimension positive
      admissible first second firstStart secondStart firstEnd secondEnd ordered inHorizon
      contact collision.precollisional
  have firstCarrier := maximalTrajectoryLinearPiece_Ioo_subset_times_of_approaches
    first firstStart firstEnd ordered
  have secondCarrier := maximalTrajectoryLinearPiece_Ioo_subset_times_of_approaches
    second secondStart secondEnd ordered
  have closureEnd : later ∈ closure (Ioo earlier later) := by
    rw [closure_Ioo ordered.ne]
    exact ⟨ordered.le, le_rfl⟩
  have leftWindow : Ioo earlier later ⊆ Icc 0 horizon ∩ Iic later := by
    intro time member
    exact ⟨⟨zero_le, member.2.le.trans inHorizon⟩, member.2.le⟩
  have firstAtEnd : trajectoryVelocity gamma first.1.particle later = v :=
    ((admissible.velocityLeftContinuous _ _ ⟨zero_le, inHorizon⟩).mono
      leftWindow).eq_const_of_mem_closure closureEnd (firstVelocity.mono firstCarrier)
  have secondAtEnd : trajectoryVelocity gamma second.1.particle later = w :=
    ((admissible.velocityLeftContinuous _ _ ⟨zero_le, inHorizon⟩).mono
      leftWindow).eq_const_of_mem_closure closureEnd (secondVelocity.mono secondCarrier)
  have strict := collisionCoefficient_lt_zero_of_collisionAtPair_of_admissibleOn
    admissible inHorizon collision
  change collisionCoefficient (trajectoryVelocity gamma first.1.particle later)
    (trajectoryVelocity gamma second.1.particle later) normalLate < 0 at strict
  simp [firstAtEnd, secondAtEnd, velocities, collisionCoefficient] at strict

/-- On the original shifted clock, two original bonds with the same
C-parent and C-child are in the same maximal ov-segment. -/
theorem AssociatedTopologicalReduction.section15PhysicalNoTwo_parentVia
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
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
  have admissible : AdmissibleTrajectoryOn epsilon gamma
      (Icc 0 (associatedTransportTime data tau)) := reduction.trajectoryAdmissible
  have horizon : reduction.events.eventTime parent ≤ associatedTransportTime data tau := by
    rw [reduction.events.collision_time ⟨parent, parentC⟩]
    exact (reduction.events.collisionEquiv ⟨parent, parentC⟩).time_mem_window.2
  exact no_two_contacts_with_later_collision reduction.dimension_at_least_two
    reduction.epsilon_pos admissible _ _ firstStart.1 secondStart.1 firstEnd.1 secondEnd.1
    (reduction.parent_time_order ⟨e, he⟩) horizon earlyCollision.precollisional.2.1 lateCollision

/-- Section 15's all-C NoTwo condition follows pointwise from the literal
associated reduction, including molecules starting above physical layer one. -/
theorem AssociatedTopologicalReduction.section15PhysicalNoTwo
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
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

/-- At any original phase point where the actual shifted equation-(3.8)
indicator is nonzero, a C-molecule satisfies NoTwo. The support predicate
is the existing associated-reduction certificate, not an arbitrary one. -/
theorem section15PhysicalNoTwo_of_associated_indicator_ne_zero
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (tau : PositiveLayerWidth)
    (allC : data.incidence.IsCMolecule)
    (initial : Boltzmann.Configuration d data.incidence.lineCount)
    (nonzero : moleculeReductionIndicator flow
      (reducesByAssociatedTopologicalReductionCertificate d data epsilon tau) initial ≠ 0) :
    data.incidence.NoTwoOvSegments := by
  have existsReduction : Nonempty (AssociatedTopologicalReduction data epsilon
      (flow.trajectory initial) tau.1) := by
    by_contra absent
    exact nonzero ((moleculeReductionIndicator_eq_zero_iff flow
      (reducesByAssociatedTopologicalReductionCertificate d data epsilon tau) initial).mpr absent)
  obtain ⟨reduction⟩ := existsReduction
  exact reduction.section15PhysicalNoTwo allC

end
end Boltzmann.Molecule
