import Boltzmann.Molecule.AssociatedTopologicalReduction
import Boltzmann.Molecule.TrajectoryPieceUniqueness

/-!
# Adjacent-edge piece ordering inside one topological reduction

At a serial collision atom the reduction's incidence law makes the piece
of the incoming edge approach the atom's event from below and the piece
of the outgoing edge approach it from above.  A single piece cannot do
both at a participating collision time, so the two pieces are distinct,
and the side-approach direction law then places the incoming piece
entirely below the outgoing one.  This is the witness-internal ordering
step of the Remark-3.9 uniqueness argument.

Everything here is proved; no boundary is consumed.
-/

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- A piece cannot approach one participating collision time from both
sides: the carrier would fill a neighborhood of the event. -/
theorem TrajectoryLinearPiece.not_approaches_both_sides {d N : ℕ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0} {epsilon : ℝ}
    (piece : TrajectoryLinearPiece gamma horizon) {t : ℝ≥0}
    (hbottom : piece.ApproachesTimeFromSide .bottom t)
    (htop : piece.ApproachesTimeFromSide .top t)
    (hcollision : ParticleParticipatesInCollisionAt epsilon gamma t
      piece.particle) : False := by
  obtain ⟨u₀, hu₀mem, hu₀gt⟩ :=
    TrajectoryLinearPiece.exists_lt_of_approaches_top htop
  rcases hbottom with hclosure | ⟨rfl, hmem⟩
  · have hS : (piece.times ∩ Set.Iio t).Nonempty := by
      rcases (piece.times ∩ Set.Iio t).eq_empty_or_nonempty with
        hempty | hsome
      · rw [hempty, closure_empty] at hclosure
        exact absurd hclosure (Set.notMem_empty _)
      · exact hsome
    obtain ⟨s₀, hs₀mem, hs₀lt⟩ := hS
    have hnhds : piece.times ∈ nhds t :=
      Filter.mem_of_superset (Ioo_mem_nhds hs₀lt hu₀gt)
        (fun u hu => piece.ordConnected.out hs₀mem hu₀mem
          ⟨le_of_lt hu.1, le_of_lt hu.2⟩)
    exact piece.not_participates_of_times_mem_nhds hnhds hcollision
  · have hnhds : piece.times ∈ nhds (0 : ℝ≥0) :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds hu₀gt)
        (fun u hu => piece.ordConnected.out hmem hu₀mem
          ⟨zero_le, le_of_lt hu⟩)
    exact piece.not_participates_of_times_mem_nhds hnhds hcollision

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}
  (r : AssociatedTopologicalReduction data epsilon gamma tau)

/-- The piece of the incoming edge at a serial collision atom approaches
the atom's event time from below and participates in that collision. -/
theorem AssociatedTopologicalReduction.serial_lower_approaches
    {atom : data.incidence.Atom}
    (hC : data.incidence.atomKind atom = .C)
    {lower upper : data.incidence.Edge}
    (hserial : data.incidence.SerialAt atom lower upper) :
    (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf lower)).1.ApproachesTimeFromSide
        .bottom (r.events.eventTime atom) ∧
      ParticleParticipatesInCollisionAt epsilon gamma
        (r.events.eventTime atom)
        (r.segmentPieceEquiv
          (data.incidence.maximalOvSegmentOf lower)).1.particle := by
  have htouch := r.collision_incidence ⟨atom, hC⟩
    (data.incidence.maximalOvSegmentOf lower) .bottom
    ⟨lower, data.incidence.mem_maximalOvSegmentOf lower, hserial.1⟩
  rw [r.events.collision_time ⟨atom, hC⟩]
  exact ⟨htouch.1, htouch.2⟩

/-- The piece of the outgoing edge at a serial collision atom approaches
the atom's event time from above and participates in that collision. -/
theorem AssociatedTopologicalReduction.serial_upper_approaches
    {atom : data.incidence.Atom}
    (hC : data.incidence.atomKind atom = .C)
    {lower upper : data.incidence.Edge}
    (hserial : data.incidence.SerialAt atom lower upper) :
    (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf upper)).1.ApproachesTimeFromSide
        .top (r.events.eventTime atom) ∧
      ParticleParticipatesInCollisionAt epsilon gamma
        (r.events.eventTime atom)
        (r.segmentPieceEquiv
          (data.incidence.maximalOvSegmentOf upper)).1.particle := by
  have htouch := r.collision_incidence ⟨atom, hC⟩
    (data.incidence.maximalOvSegmentOf upper) .top
    ⟨upper, data.incidence.mem_maximalOvSegmentOf upper, hserial.2.1⟩
  rw [r.events.collision_time ⟨atom, hC⟩]
  exact ⟨htouch.1, htouch.2⟩

/-- The pieces of the two serial edges at one collision atom share the
particle. -/
theorem AssociatedTopologicalReduction.serial_pieces_same_particle
    {atom : data.incidence.Atom}
    {lower upper : data.incidence.Edge}
    (hserial : data.incidence.SerialAt atom lower upper) :
    (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf lower)).1.particle =
      (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf upper)).1.particle :=
  r.sameLine_sameParticle _ _
    ⟨lower, data.incidence.mem_maximalOvSegmentOf lower,
      upper, data.incidence.mem_maximalOvSegmentOf upper, hserial.2.2⟩

/-- At a serial collision atom the incoming piece lies entirely below the
outgoing piece: the witness-internal adjacency ordering. -/
theorem AssociatedTopologicalReduction.serial_pieces_ordered
    {atom : data.incidence.Atom}
    (hC : data.incidence.atomKind atom = .C)
    {lower upper : data.incidence.Edge}
    (hserial : data.incidence.SerialAt atom lower upper) :
    ∀ s ∈ (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf lower)).1.times,
      ∀ u ∈ (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf upper)).1.times, s < u := by
  obtain ⟨hbot, hpart⟩ := r.serial_lower_approaches hC hserial
  obtain ⟨htop, -⟩ := r.serial_upper_approaches hC hserial
  have hparticle := r.serial_pieces_same_particle hserial
  have hne : r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf lower) ≠
        r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf upper) := by
    intro heq
    apply TrajectoryLinearPiece.not_approaches_both_sides
      (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf lower)).1 hbot ?_ hpart
    rw [heq]
    exact htop
  exact maximalTrajectoryLinearPiece_forall_lt_of_approaches
    _ _ hparticle hne hbot htop

end

end Boltzmann.Molecule
