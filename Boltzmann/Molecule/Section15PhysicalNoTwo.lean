module

public import Boltzmann.Molecule.Proposition104NoTwoOvSegments
public import Boltzmann.Molecule.LocalAdmissibleCollisionContact
public import Boltzmann.Molecule.CMoleculeCSkeleton
public import Boltzmann.Molecule.Cutting.ToyUp

/-!
# Pointwise physical NoTwo for Section 15's C-molecules

Locked source: arXiv:2408.07818v3, Proposition 10.4(2), used throughout
Section 15. The existing Euclidean two-contact theorem forces persistent
contact when two distinct maximal free-flight segments join two events.
If the later event is a genuine collision, its actual velocity jump and
local incoming continuity instead force a strictly negative incoming
coefficient. These two conclusions are incompatible.

For a C-molecule every maximal ov-segment is one original edge. Its two
distinct incident atoms force opposite side incidences, and the original
parent-time order forces both edges to have the same temporal orientation.
Consequently an actual Definition-3.8 reduction proves NoTwo directly.

All statements are pointwise on the same actual trajectory, closed event
carrier and original molecule. No almost-everywhere specialization, external
collision bound, endpoint-injectivity hypothesis or NoTwo assumption is used.
The general OO persistent-contact issue is not asserted to be resolved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Set
open scoped NNReal Topology

noncomputable section

/-- Distinct maximal segments cannot join an earlier event to a later
genuine C-event in an actual topological reduction. -/
theorem TopologicalReduction.section15PhysicalNoTwo_oriented_of_later_collision
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : TopologicalReduction data epsilon gamma tau)
    (first second : data.incidence.MaximalOvSegment)
    (earlier later : data.incidence.Atom)
    (laterC : data.incidence.atomKind later = .C)
    (firstEarlier : first.IncidentAtOnSide earlier .top)
    (secondEarlier : second.IncidentAtOnSide earlier .top)
    (firstLater : first.IncidentAtOnSide later .bottom)
    (secondLater : second.IncidentAtOnSide later .bottom)
    (ordered : reduction.events.eventTime earlier < reduction.events.eventTime later) :
    first = second := by
  by_contra different
  obtain ⟨_, _, _, incoming, x, v, y, w, _, firstVelocity, _, secondVelocity,
      velocities, _, _⟩ :=
    reduction.persistent_contact_of_two_distinct_segments first second different
      earlier later firstEarlier secondEarlier firstLater secondLater ordered
  let event : data.incidence.CollisionAtom := ⟨later, laterC⟩
  have firstTouch := reduction.collision_incidence event first .bottom firstLater
  have secondTouch := reduction.collision_incidence event second .bottom secondLater
  dsimp only [TrajectoryLinearPiece.TouchesCollisionOnSide] at firstTouch secondTouch
  rw [← reduction.events.collision_time event] at firstTouch secondTouch
  have horizon := (reduction.eventTime_mem_reductionTimeWindow later).2
  have admissible : AdmissibleTrajectoryOn epsilon gamma
      (Icc 0 (reductionHorizon data tau)) := by
    simpa only [reductionTimeWindow] using reduction.trajectoryAdmissible
  have firstStart : (reduction.segmentPieceEquiv first).1.ApproachesTimeFromSide
      .top (reduction.events.eventTime earlier) := by
    cases kind : data.incidence.atomKind earlier with
    | C =>
        have touch := reduction.collision_incidence ⟨earlier, kind⟩ first .top firstEarlier
        dsimp only [TrajectoryLinearPiece.TouchesCollisionOnSide] at touch
        rw [← reduction.events.collision_time ⟨earlier, kind⟩] at touch
        exact touch.1
    | O =>
        have touch := reduction.overlap_incidence ⟨earlier, kind⟩ first .top firstEarlier
        dsimp only [TrajectoryLinearPiece.TouchesOverlapOnSide] at touch
        rw [← reduction.events.overlap_time ⟨earlier, kind⟩] at touch
        exact touch.1
  have secondStart : (reduction.segmentPieceEquiv second).1.ApproachesTimeFromSide
      .top (reduction.events.eventTime earlier) := by
    cases kind : data.incidence.atomKind earlier with
    | C =>
        have touch := reduction.collision_incidence ⟨earlier, kind⟩ second .top secondEarlier
        dsimp only [TrajectoryLinearPiece.TouchesCollisionOnSide] at touch
        rw [← reduction.events.collision_time ⟨earlier, kind⟩] at touch
        exact touch.1
    | O =>
        have touch := reduction.overlap_incidence ⟨earlier, kind⟩ second .top secondEarlier
        dsimp only [TrajectoryLinearPiece.TouchesOverlapOnSide] at touch
        rw [← reduction.events.overlap_time ⟨earlier, kind⟩] at touch
        exact touch.1
  have firstCarrier := maximalTrajectoryLinearPiece_Ioo_subset_times_of_approaches
    (reduction.segmentPieceEquiv first) firstStart firstTouch.1 ordered
  have secondCarrier := maximalTrajectoryLinearPiece_Ioo_subset_times_of_approaches
    (reduction.segmentPieceEquiv second) secondStart secondTouch.1 ordered
  have closureEnd : reduction.events.eventTime later ∈
      closure (Ioo (reduction.events.eventTime earlier) (reduction.events.eventTime later)) := by
    rw [closure_Ioo ordered.ne]
    exact ⟨ordered.le, le_rfl⟩
  have leftWindow : Ioo (reduction.events.eventTime earlier) (reduction.events.eventTime later) ⊆
      Icc 0 (reductionHorizon data tau) ∩ Iic (reduction.events.eventTime later) := by
    intro time member
    exact ⟨⟨zero_le, member.2.le.trans horizon⟩, member.2.le⟩
  have firstEnd : trajectoryVelocity gamma (reduction.segmentPieceEquiv first).1.particle
      (reduction.events.eventTime later) = v :=
    ((admissible.velocityLeftContinuous _ _ ⟨zero_le, horizon⟩).mono
      leftWindow).eq_const_of_mem_closure closureEnd (firstVelocity.mono firstCarrier)
  have secondEnd : trajectoryVelocity gamma (reduction.segmentPieceEquiv second).1.particle
      (reduction.events.eventTime later) = w :=
    ((admissible.velocityLeftContinuous _ _ ⟨zero_le, horizon⟩).mono
      leftWindow).eq_const_of_mem_closure closureEnd (secondVelocity.mono secondCarrier)
  obtain ⟨other, normal, collision⟩ := firstTouch.2
  obtain ⟨other', normal', collision'⟩ := secondTouch.2
  rcases collision.eq_or_swap collision' with same | swapped
  · exact incoming.1 same.1
  · have actual := collision
    rw [swapped.2] at actual
    have strict := collisionCoefficient_lt_zero_of_collisionAtPair_of_admissibleOn
      admissible horizon actual
    change collisionCoefficient
      (trajectoryVelocity gamma (reduction.segmentPieceEquiv first).1.particle
        (reduction.events.eventTime later))
      (trajectoryVelocity gamma (reduction.segmentPieceEquiv second).1.particle
        (reduction.events.eventTime later)) normal < 0 at strict
    simp [firstEnd, secondEnd, velocities, collisionCoefficient] at strict

namespace RawIncidence

/-- In a C-molecule the original edge of a segment containing two distinct
atoms has opposite-side incidences at exactly those atoms. -/
theorem section15PhysicalNoTwo_parentVia_or_swap
    (M : RawIncidence) (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {a b : M.Atom} (different : a ≠ b) {edge : M.Edge}
    (ha : a ∈ M.segmentAtoms edge) (hb : b ∈ M.segmentAtoms edge) :
    M.ParentVia edge a b ∨ M.ParentVia edge b a := by
  obtain ⟨p, hpa, hpe⟩ := (M.mem_segmentAtoms edge a).mp ha
  obtain ⟨q, hqb, hqe⟩ := (M.mem_segmentAtoms edge b).mp hb
  have hp : M.EdgeAtAtomOnSide a (M.portSide p) edge :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨p, hpa, rfl, ((allC.sameMaximalOvSegment_iff_eq _ _).mp hpe).symm⟩
  have hq : M.EdgeAtAtomOnSide b (M.portSide q) edge :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨q, hqb, rfl, ((allC.sameMaximalOvSegment_iff_eq _ _).mp hqe).symm⟩
  cases hps : M.portSide p <;> cases hqs : M.portSide q
  · rw [hps] at hp
    rw [hqs] at hq
    exact (different (path.eq_atom_of_edgeAtAtomOnSide hp hq)).elim
  · rw [hps] at hp
    rw [hqs] at hq
    exact Or.inl (M.parentVia_of_edgeAtAtomOnSide path hp hq)
  · rw [hps] at hp
    rw [hqs] at hq
    exact Or.inr (M.parentVia_of_edgeAtAtomOnSide path hq hp)
  · rw [hps] at hp
    rw [hqs] at hq
    exact (different (path.eq_atom_of_edgeAtAtomOnSide hp hq)).elim

end RawIncidence

/-- The actual reduction identifies two original parallel oriented bonds
when their parent is a genuine collision. This uses actual edge classes,
not an assumed simple-graph endpoint map. -/
theorem TopologicalReduction.section15PhysicalNoTwo_parentVia
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : TopologicalReduction data epsilon gamma tau)
    {parent child : data.incidence.Atom} {e f : data.incidence.Edge}
    (parentC : data.incidence.atomKind parent = .C)
    (he : data.incidence.ParentVia e parent child)
    (hf : data.incidence.ParentVia f parent child) :
    data.incidence.SameMaximalOvSegment e f := by
  have equal := reduction.section15PhysicalNoTwo_oriented_of_later_collision
    (data.incidence.maximalOvSegmentOf e) (data.incidence.maximalOvSegmentOf f)
    child parent parentC
    ⟨e, data.incidence.mem_maximalOvSegmentOf e, he.2.2⟩
    ⟨f, data.incidence.mem_maximalOvSegmentOf f, hf.2.2⟩
    ⟨e, data.incidence.mem_maximalOvSegmentOf e, he.2.1⟩
    ⟨f, data.incidence.mem_maximalOvSegmentOf f, hf.2.1⟩
    (reduction.parent_time_order ⟨e, he⟩)
  exact (data.incidence.maximalOvSegmentEdges_eq_iff e f).mp
    (congrArg Subtype.val equal)

/-- Section 15's internal NoTwo prerequisite is a theorem for a C-molecule
with a genuine pointwise Definition-3.8 reduction on the original path. -/
theorem TopologicalReduction.section15PhysicalNoTwo
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : TopologicalReduction data epsilon gamma tau)
    (allC : data.incidence.IsCMolecule) :
    data.incidence.NoTwoOvSegments := by
  intro a b different e f hae hbe haf hbf
  have path := reduction.moleculeWellFormed.linePathWellFormed
  rcases data.incidence.section15PhysicalNoTwo_parentVia_or_swap path allC different hae hbe
      with he | he <;>
    rcases data.incidence.section15PhysicalNoTwo_parentVia_or_swap path allC different haf hbf
      with hf | hf
  · exact reduction.section15PhysicalNoTwo_parentVia (allC a) he hf
  · exact (lt_asymm (reduction.parent_time_order ⟨e, he⟩)
      (reduction.parent_time_order ⟨f, hf⟩)).elim
  · exact (lt_asymm (reduction.parent_time_order ⟨e, he⟩)
      (reduction.parent_time_order ⟨f, hf⟩)).elim
  · exact reduction.section15PhysicalNoTwo_parentVia (allC b) he hf

end
end Boltzmann.Molecule
