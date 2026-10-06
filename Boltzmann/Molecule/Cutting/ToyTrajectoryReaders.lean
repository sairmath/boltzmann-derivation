module

public import Boltzmann.Molecule.AssociatedTopologicalReduction
public import Boltzmann.Molecule.TrajectoryPieceUniqueness
public import Boltzmann.Molecule.Definition715PhysicalAffineContactBridge

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Readers from actual trajectory pieces

The phase reader below is the unique affine coefficient pair of the actual
nonempty free-flight carrier.  Incoming endpoint identities follow from the
trajectory's position continuity and left-continuous velocity convention.
They supply the phase-alignment fields of the existing physical contact
bridge; no arbitrary associated phase values or synthetic trajectory are
introduced.  These are conditional representation theorems for an actual
trajectory and reduction, not an existence or nonzero-support assertion.
-/

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

namespace TrajectoryLinearPiece

variable {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}

/-- The actual time-zero affine coefficients of this free-flight piece. -/
def toyVirtualPhase (piece : TrajectoryLinearPiece gamma horizon) : PhasePoint d :=
  ⟨piece.freeFlight.choose, piece.freeFlight.choose_spec.choose⟩

/-- The chosen reader obeys the literal position and velocity laws on its
original time carrier. -/
theorem toyVirtualPhase_spec (piece : TrajectoryLinearPiece gamma horizon) :
    Set.EqOn (trajectoryPosition gamma piece.particle)
      (fun t => piece.toyVirtualPhase.1 + (t : ℝ) • piece.toyVirtualPhase.2)
      piece.times ∧
    Set.EqOn (trajectoryVelocity gamma piece.particle)
      (fun _ => piece.toyVirtualPhase.2) piece.times :=
  piece.freeFlight.choose_spec.choose_spec

/-- Nonemptiness of the actual carrier makes the affine reader unique. -/
theorem toyVirtualPhase_unique (piece : TrajectoryLinearPiece gamma horizon)
    (z : PhasePoint d)
    (hposition : Set.EqOn (trajectoryPosition gamma piece.particle)
      (fun t => z.1 + (t : ℝ) • z.2) piece.times)
    (hvelocity : Set.EqOn (trajectoryVelocity gamma piece.particle)
      (fun _ => z.2) piece.times) : piece.toyVirtualPhase = z := by
  obtain ⟨time, htime⟩ := piece.nonempty
  have hv := (piece.toyVirtualPhase_spec.2 htime).symm.trans (hvelocity htime)
  have hx := (piece.toyVirtualPhase_spec.1 htime).symm.trans (hposition htime)
  dsimp only at hv hx
  rw [hv] at hx
  exact Prod.ext (add_right_cancel hx) hv

/-- Free transport of the actual reader recovers the full physical phase
at every time belonging to the represented piece. -/
theorem toy_phase_eq_freeTransport (piece : TrajectoryLinearPiece gamma horizon)
    {time : ℝ≥0} (htime : time ∈ piece.times) :
    gamma time piece.particle = Kinetic.freeTransport (time : ℝ)
      piece.toyVirtualPhase :=
  Prod.ext (piece.toyVirtualPhase_spec.1 htime) (piece.toyVirtualPhase_spec.2 htime)

private theorem toy_position_eq_of_mem_closure_within
    (piece : TrajectoryLinearPiece gamma horizon) {times : Set ℝ≥0}
    (hsubset : times ⊆ piece.times) {time : ℝ≥0}
    (htime : time ∈ closure times)
    (hcontinuous : ContinuousWithinAt (trajectoryPosition gamma piece.particle)
      times time) :
    trajectoryPosition gamma piece.particle time =
      piece.toyVirtualPhase.1 + (time : ℝ) • piece.toyVirtualPhase.2 := by
  have haffine : Continuous (fun t : ℝ≥0 =>
      piece.toyVirtualPhase.1 + (t : ℝ) • piece.toyVirtualPhase.2) :=
    continuous_const.add (NNReal.continuous_coe.smul continuous_const)
  have hzero := (hcontinuous.sub haffine.continuousAt.continuousWithinAt).eq_const_of_mem_closure
    htime (c := 0) (by
      intro t ht
      exact sub_eq_zero.mpr (piece.toyVirtualPhase_spec.1 (hsubset ht)))
  exact sub_eq_zero.mp hzero

/-- Actual position continuity preserves the same affine position at both
endpoint closures, including an outgoing germ's event endpoint. -/
theorem toy_position_eq_at_closure (piece : TrajectoryLinearPiece gamma horizon)
    (hcontinuous : Continuous (trajectoryPosition gamma piece.particle))
    {time : ℝ≥0} (htime : time ∈ closure piece.times) :
    trajectoryPosition gamma piece.particle time =
      piece.toyVirtualPhase.1 + (time : ℝ) • piece.toyVirtualPhase.2 :=
  piece.toy_position_eq_of_mem_closure_within (Set.Subset.refl _)
    htime hcontinuous.continuousAt.continuousWithinAt

/-- Local admissibility on the actual closed horizon suffices for the full
incoming endpoint identity.  No outgoing velocity is identified with the
left-continuous value at a collision. -/
theorem toy_phase_eq_at_bottom_of_admissibleOn
    (piece : TrajectoryLinearPiece gamma horizon) {epsilon : ℝ}
    (hadmissible : AdmissibleTrajectoryOn epsilon gamma (Set.Icc 0 horizon))
    {time : ℝ≥0} (htime : time ∈ Set.Icc 0 horizon)
    (hbottom : piece.ApproachesTimeFromSide .bottom time) :
    gamma time piece.particle = Kinetic.freeTransport (time : ℝ)
      piece.toyVirtualPhase := by
  rcases hbottom with hclosure | ⟨_, hmem⟩
  · have hwindow : piece.times ∩ Set.Iio time ⊆ Set.Icc 0 horizon := by
      intro t ht
      exact ⟨zero_le, ht.2.le.trans htime.2⟩
    have hposition := piece.toy_position_eq_of_mem_closure_within
      Set.inter_subset_left hclosure
      ((hadmissible.positionContinuous piece.particle time htime).mono hwindow)
    have hvelocity := (hadmissible.velocityLeftContinuous piece.particle time htime).mono
      (show piece.times ∩ Set.Iio time ⊆ Set.Icc 0 horizon ∩ Set.Iic time from
        fun t ht => ⟨hwindow ht, show t ≤ time from le_of_lt ht.2⟩)
    exact Prod.ext hposition (hvelocity.eq_const_of_mem_closure hclosure
      (fun _ ht => piece.toyVirtualPhase_spec.2 ht.1))
  · exact piece.toy_phase_eq_freeTransport hmem

/-- The globally admissible specialization uses only actual trajectory
continuity and the incoming approach of this piece. -/
theorem toy_phase_eq_at_bottom (piece : TrajectoryLinearPiece gamma horizon)
    {epsilon : ℝ} (hadmissible : AdmissibleTrajectory epsilon gamma)
    {time : ℝ≥0} (hbottom : piece.ApproachesTimeFromSide .bottom time) :
    gamma time piece.particle = Kinetic.freeTransport (time : ℝ)
      piece.toyVirtualPhase := by
  rcases hbottom with hclosure | ⟨_, hmem⟩
  · have hposition := piece.toy_position_eq_at_closure
      (hadmissible.positionContinuous piece.particle)
      (closure_mono Set.inter_subset_left hclosure)
    have hvelocity := (hadmissible.velocityLeftContinuous piece.particle time).mono
      (show piece.times ∩ Set.Iio time ⊆ Set.Iic time from
        fun t ht => show t ≤ time from le_of_lt ht.2)
    exact Prod.ext hposition (hvelocity.eq_const_of_mem_closure hclosure
      (fun _ ht => piece.toyVirtualPhase_spec.2 ht.1))
  · exact piece.toy_phase_eq_freeTransport hmem

end TrajectoryLinearPiece

/-- Local admissibility on a nonnegative closed horizon already supplies
all incoming times of an event in that horizon.  Together with its actual
outgoing collision law it excludes a zero collision coefficient. -/
theorem toy_collisionCoefficient_lt_zero_of_admissibleOn
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {horizon time : ℝ≥0}
    (hadmissible : AdmissibleTrajectoryOn epsilon gamma (Set.Icc 0 horizon))
    (htime : time ∈ Set.Icc 0 horizon) {first second : Fin N} {omega : Velocity d}
    (hcollision : CollisionAtPair epsilon gamma time first second omega) :
    collisionCoefficient (Boltzmann.velocity (gamma time first))
      (Boltzmann.velocity (gamma time second)) omega < 0 := by
  apply lt_of_le_of_ne hcollision.precollisional.2.2
  intro hzero
  have hleft : VelocityLeftContinuousAt gamma first time :=
    (hadmissible.velocityLeftContinuous first time htime).mono
      (show Set.Iic time ⊆ Set.Icc 0 horizon ∩ Set.Iic time from
        fun _ ht => ⟨⟨zero_le, ht.trans htime.2⟩, ht⟩)
  have hright : ContinuousWithinAt (trajectoryVelocity gamma first) (Set.Ioi time) time := by
    change Filter.Tendsto (trajectoryVelocity gamma first)
      (nhdsWithin time (Set.Ioi time)) (nhds (trajectoryVelocity gamma first time))
    simpa [HasOutgoingVelocityAt, postVelocity, hzero, trajectoryVelocity] using
      hcollision.hasOutgoingVelocity_first
  exact hcollision.discontinuities.first
    (continuousAt_iff_continuous_left_right.2
      ⟨hleft, continuousWithinAt_Ioi_iff_Ici.1 hright⟩)

namespace AssociatedTopologicalReduction

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}

/-- Every original edge reads the unique affine phase of its actual
represented maximal trajectory piece. -/
def toyEdgePhase (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (edge : data.incidence.Edge) : PhasePoint d :=
  (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.toyVirtualPhase

/-- The atom-time reader is the actual event time in the shifted local
clock of the associated reduction. -/
def toyAtomTime (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.Atom) : ℝ :=
  reduction.events.eventTime atom

/-- An incoming segment's virtual phase agrees with its actual particle
phase at the represented collision; local reduction admissibility suffices. -/
theorem toy_segment_phase_at_collision
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.CollisionAtom) (segment : data.incidence.MaximalOvSegment)
    (hincident : segment.IncidentAtOnSide atom.1 .bottom) :
    gamma (reduction.events.eventTime atom.1)
      (reduction.segmentPieceEquiv segment).1.particle =
      Kinetic.freeTransport (reduction.toyAtomTime atom.1)
        (reduction.segmentPieceEquiv segment).1.toyVirtualPhase := by
  simpa only [toyAtomTime, reduction.events.collision_time atom] using
    (reduction.segmentPieceEquiv segment).1.toy_phase_eq_at_bottom_of_admissibleOn
      reduction.trajectoryAdmissible
      (reduction.events.collisionEquiv atom).time_mem_window
      (reduction.collision_incidence atom segment .bottom hincident).1

/-- The previous endpoint equality uses the original edge identity and its
actual incoming port, without replacing edges by a cardinality model. -/
theorem toy_edge_phase_at_collision
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.CollisionAtom) (edge : data.incidence.Edge)
    (hincident : data.incidence.EdgeAtAtomOnSide atom.1 .bottom edge) :
    gamma (reduction.events.eventTime atom.1)
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.particle =
      Kinetic.freeTransport (reduction.toyAtomTime atom.1) (reduction.toyEdgePhase edge) :=
  reduction.toy_segment_phase_at_collision atom _
    ⟨edge, data.incidence.mem_maximalOvSegmentOf edge, hincident⟩

/-- Two distinct original incoming segments at one event correspond to
distinct actual particles, by maximal-piece uniqueness on that same side. -/
theorem toy_incoming_particles_ne
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.CollisionAtom) (first second : data.incidence.MaximalOvSegment)
    (hdistinct : first ≠ second)
    (hfirst : first.IncidentAtOnSide atom.1 .bottom)
    (hsecond : second.IncidentAtOnSide atom.1 .bottom) :
    (reduction.segmentPieceEquiv first).1.particle ≠
      (reduction.segmentPieceEquiv second).1.particle := by
  intro hparticle
  exact hdistinct (reduction.segmentPieceEquiv.injective
    (maximalTrajectoryLinearPiece_eq_of_approaches_bottom _ _ hparticle
      (reduction.collision_incidence atom first .bottom hfirst).1
      (reduction.collision_incidence atom second .bottom hsecond).1))

/-- Actual collision participation and distinct incoming pieces determine
the physical ordered colliding pair; the normal is a genuine event witness. -/
theorem toy_collisionAtPair_of_incoming_segments
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.CollisionAtom) (first second : data.incidence.MaximalOvSegment)
    (hdistinct : first ≠ second)
    (hfirst : first.IncidentAtOnSide atom.1 .bottom)
    (hsecond : second.IncidentAtOnSide atom.1 .bottom) :
    ∃ omega : Velocity d, CollisionAtPair epsilon gamma (reduction.events.eventTime atom.1)
      (reduction.segmentPieceEquiv first).1.particle
      (reduction.segmentPieceEquiv second).1.particle omega := by
  obtain ⟨other, omega, hcollision⟩ :=
    (reduction.collision_incidence atom first .bottom hfirst).2
  obtain ⟨_, _, hsecondCollision⟩ :=
    (reduction.collision_incidence atom second .bottom hsecond).2
  have hneq := reduction.toy_incoming_particles_ne atom first second hdistinct hfirst hsecond
  rcases (hcollision.discontinuities.only _).mp hsecondCollision.discontinuities.first with
    heq | heq
  · exact False.elim (hneq heq.symm)
  · refine ⟨omega, ?_⟩
    rw [reduction.events.collision_time atom, heq]
    exact hcollision

/-- Actual incoming incidence discharges both phase-alignment fields of
the physical-to-affine bridge.  The reduction's own local admissibility
also derives the strict sign of this realized collision. -/
theorem toy_physicalAffineContactBridge_of_incoming_segments
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.CollisionAtom) (first second : data.incidence.MaximalOvSegment)
    (hdistinct : first ≠ second)
    (hfirst : first.IncidentAtOnSide atom.1 .bottom)
    (hsecond : second.IncidentAtOnSide atom.1 .bottom) :
    ∃ omega : Velocity d, Definition715PhysicalAffineContactBridge epsilon gamma
      (reduction.events.eventTime atom.1)
      (reduction.segmentPieceEquiv first).1.particle
      (reduction.segmentPieceEquiv second).1.particle omega
      ((reduction.segmentPieceEquiv first).1.toyVirtualPhase,
        (reduction.segmentPieceEquiv second).1.toyVirtualPhase) := by
  obtain ⟨omega, hcollision⟩ :=
    reduction.toy_collisionAtPair_of_incoming_segments atom first second hdistinct hfirst hsecond
  have htime : reduction.events.eventTime atom.1 ∈
      Set.Icc 0 (associatedTransportTime data tau) := by
    rw [reduction.events.collision_time atom]
    exact (reduction.events.collisionEquiv atom).time_mem_window
  exact ⟨omega, Definition715PhysicalAffineContactBridge.ofCollisionAtPair_of_strict
    reduction.epsilon_pos hcollision
    (toy_collisionCoefficient_lt_zero_of_admissibleOn
      reduction.trajectoryAdmissible htime hcollision)
    (reduction.toy_segment_phase_at_collision atom first hfirst)
    (reduction.toy_segment_phase_at_collision atom second hsecond)⟩

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule
