module

public import Boltzmann.Molecule.TrajectoryPieceCollisionSideBounds
public import Boltzmann.Molecule.AssociatedTopologicalReduction
public import Boltzmann.Molecule.Definition73OvSegmentTimeCellConnected
public import Boltzmann.Molecule.MaximalOvSegmentCollisionBoundaries

/-!
# Actual represented pieces lie in their original ov-segment time cells

Locked source: arXiv:2408.07818v3, Definition 3.1(4),
Definitions 3.7--3.8 and Remark 7.4(1), printed pages 26--28 and 64.
An actual associated reduction provides strict parent order and genuine
collision-side incidences of its represented pieces. The original maximal
oriented ov-segment equivalence identifies the actual first and last edges
with members of the original represented edge class. Maximality proves
that any atom top-incident to the first edge or bottom-incident to the last
edge is a C-atom, without a boundary-kind or C-only molecule assumption.

The actual collision-side bounds therefore put every time of the represented
global piece strictly after each lower boundary event and at or before each
upper boundary event. The proved outer-incidence description identifies
these inequalities with membership in the ORIGINAL ov-segment time cell.
Only the actual local admissibility already stored in the reduction is used.

The query need not lie in the closed reduction horizon: the whole global
piece carrier is retained, including terminal outgoing germs. No phase
alignment, normalized particle count, regular-contact hypothesis, atom-time
injectivity, maximal-piece coverage premise or physical-flow identity is
assumed or asserted. Times here are the literal LOCAL event times cast to
real numbers, not the shifted absolute atom times.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction

open Classical Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Every point of an actual represented global piece belongs to the
literal local-time cell of its original maximal ov-segment. -/
theorem mem_definition73OvSegmentTimeCell_of_mem_segmentPiece
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (segment : data.incidence.MaximalOvSegment) (query : ℝ≥0)
    (member : query ∈ (r.segmentPieceEquiv segment).1.times) :
    query ∈ definition73OvSegmentTimeCell
      (fun atom ↦ (r.events.eventTime atom : ℝ)) segment := by
  let hpath := r.moleculeWellFormed.linePathWellFormed
  let times : Definition73RealAtomTimes data.incidence :=
    fun atom ↦ (r.events.eventTime atom : ℝ)
  have order : ∀ parent child, data.incidence.Parent parent child →
      times child < times parent := by
    intro parent child relation
    exact NNReal.coe_lt_coe.mpr (r.parent_time_order relation)
  let oriented :=
    ((RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv hpath).symm segment).1
  have maximal : oriented.IsMaximal :=
    ((RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv hpath).symm segment).2
  have bridge : oriented.edges.toFinset = segment.1 :=
    RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv_symm_toFinset hpath segment
  have firstMember : oriented.firstEdge ∈ segment.1 := by
    rw [← bridge]
    exact List.mem_toFinset.mpr oriented.firstEdge_mem
  have lastMember : oriented.lastEdge ∈ segment.1 := by
    rw [← bridge]
    exact List.mem_toFinset.mpr oriented.lastEdge_mem
  apply (hpath.mem_definition73OvSegmentTimeCell_iff_outerIncidences
    times order segment query).mpr
  constructor
  · intro atom incidence
    have kind := maximal.atomKind_eq_C_of_top_incidence_firstEdge hpath incidence
    let collisionAtom : data.incidence.CollisionAtom := ⟨atom, kind⟩
    have touch := r.collision_incidence collisionAtom segment .top
      ⟨oriented.firstEdge, firstMember, incidence⟩
    have bound := (r.segmentPieceEquiv segment).1.collisionTime_lt_of_touchesCollisionOnSide_top
      r.trajectoryAdmissible (r.events.collisionEquiv collisionAtom) touch query member
    rw [← r.events.collision_time collisionAtom] at bound
    exact NNReal.coe_lt_coe.mpr bound
  · intro atom incidence
    have kind := maximal.atomKind_eq_C_of_bottom_incidence_lastEdge hpath incidence
    let collisionAtom : data.incidence.CollisionAtom := ⟨atom, kind⟩
    have touch := r.collision_incidence collisionAtom segment .bottom
      ⟨oriented.lastEdge, lastMember, incidence⟩
    have bound := (r.segmentPieceEquiv segment).1.le_collisionTime_of_touchesCollisionOnSide_bottom
      (r.events.collisionEquiv collisionAtom) touch query member
    rw [← r.events.collision_time collisionAtom] at bound
    exact NNReal.coe_le_coe.mpr bound

end

end Boltzmann.Molecule.AssociatedTopologicalReduction
