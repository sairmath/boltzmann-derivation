module

public import Boltzmann.HardSphere.AlexanderMaximalPieceCoverage
public import Boltzmann.HardSphere.AlexanderIncomingParticleFlight

/-!
# Genuine global maximal pieces containing actual incoming flights

Shared-time free-flight gluing proves that a real subpiece lies in the
unique actual global maximal piece through any one of its observations.
Consequently an actual flight on `(a,b]` determines one unique maximal
piece, not a cardinality-selected representative. It approaches `a` from
the top and `b` from the bottom, preserving the molecular temporal sides.

A piece cannot approach the SAME participating collision from both sides,
including the initial zero-time case. These are physical carrier lemmas;
they do not identify the complete closed-horizon piece carrier with a
strict incoming-prefix edge carrier at a terminal collision.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Set Filter
open scoped NNReal Topology

/-- A real same-particle subpiece sharing an actual observation with a
maximal piece is contained in it, by free-flight gluing and global maximality. -/
theorem alexander_subpiece_subset_of_shared_time {d N : ℕ} {γ : RawTrajectory d N}
    {horizon : ℝ≥0} (maximal : MaximalTrajectoryLinearPiece γ horizon)
    (piece : TrajectoryLinearPiece γ horizon) (owner : piece.particle = maximal.1.particle)
    {t : ℝ≥0} (inPiece : t ∈ piece.times) (inMaximal : t ∈ maximal.1.times) :
    piece.times ⊆ maximal.1.times := by
  have flight : ParticleFreeFlightOn γ maximal.1.particle piece.times := by
    rw [← owner]
    exact piece.freeFlight
  let union : TrajectoryLinearPiece γ horizon :=
    { particle := maximal.1.particle
      times := maximal.1.times ∪ piece.times
      nonempty := maximal.1.nonempty.mono subset_union_left
      ordConnected := ordConnected_union_of_mem maximal.1.ordConnected piece.ordConnected
        inMaximal inPiece
      closureMeetsHorizon := maximal.1.closureMeetsHorizon.mono
        (inter_subset_inter_left _ (closure_mono subset_union_left))
      freeFlight := particleFreeFlightOn_union maximal.1.freeFlight flight inMaximal inPiece }
  exact subset_union_right.trans
    ((maximal.1.isMaximal_iff.mp maximal.2) union ⟨rfl, subset_union_left⟩)

/-- Any actual subpiece with an observation inside the horizon has one
unique global maximal containing piece of the SAME physical particle. -/
theorem alexander_existsUnique_maximalPiece_containing {d N : ℕ} {γ : RawTrajectory d N}
    {horizon : ℝ≥0} (piece : TrajectoryLinearPiece γ horizon)
    {t : ℝ≥0} (member : t ∈ piece.times) (within : t ≤ horizon) :
    ∃! maximal : MaximalTrajectoryLinearPiece γ horizon,
      maximal.1.particle = piece.particle ∧ piece.times ⊆ maximal.1.times := by
  obtain ⟨maximal, owner, atTime⟩ :=
    alexander_exists_maximalTrajectoryLinearPiece_at γ horizon piece.particle t within
  refine ⟨maximal, ⟨owner, alexander_subpiece_subset_of_shared_time maximal piece
    owner.symm member atTime⟩, ?_⟩
  intro other condition
  exact maximalTrajectoryLinearPiece_eq_of_mem other maximal
    (condition.1.trans owner.symm) (condition.2 member) atTime

/-- A nonempty actual incoming flight determines exactly one global
maximal piece, including the real incoming phase at its right endpoint. -/
theorem alexander_existsUnique_maximalPiece_of_Ioc_flight
    {d N : ℕ} {γ : RawTrajectory d N} {horizon a b : ℝ≥0} {particle : Fin N}
    (flight : ParticleFreeFlightOn γ particle (Ioc a b)) (order : a < b) (within : b ≤ horizon) :
    ∃! maximal : MaximalTrajectoryLinearPiece γ horizon,
      maximal.1.particle = particle ∧ Ioc a b ⊆ maximal.1.times := by
  let piece : TrajectoryLinearPiece γ horizon :=
    { particle := particle
      times := Ioc a b
      nonempty := ⟨b, order, le_rfl⟩
      ordConnected := inferInstance
      closureMeetsHorizon := ⟨b, subset_closure ⟨order, le_rfl⟩, zero_le, within⟩
      freeFlight := flight }
  exact alexander_existsUnique_maximalPiece_containing piece ⟨order, le_rfl⟩ within

/-- A closed actual flight has a unique global maximal containing piece,
including a singleton interval. No positive-duration premise drops zero. -/
theorem alexander_existsUnique_maximalPiece_of_Icc_flight
    {d N : ℕ} {γ : RawTrajectory d N} {horizon a b : ℝ≥0} {particle : Fin N}
    (flight : ParticleFreeFlightOn γ particle (Icc a b)) (order : a ≤ b) (within : b ≤ horizon) :
    ∃! maximal : MaximalTrajectoryLinearPiece γ horizon,
      maximal.1.particle = particle ∧ Icc a b ⊆ maximal.1.times := by
  let piece : TrajectoryLinearPiece γ horizon :=
    { particle := particle
      times := Icc a b
      nonempty := ⟨b, order, le_rfl⟩
      ordConnected := inferInstance
      closureMeetsHorizon := ⟨b, subset_closure ⟨order, le_rfl⟩, zero_le, within⟩
      freeFlight := flight }
  exact alexander_existsUnique_maximalPiece_containing piece ⟨order, le_rfl⟩ within

/-- Containing a positive incoming interval gives its two correct
temporal approaches: outgoing/top at the left, incoming/bottom at the right. -/
theorem TrajectoryLinearPiece.alexander_approaches_of_Ioc_subset
    {d N : ℕ} {γ : RawTrajectory d N} {horizon a b : ℝ≥0}
    (piece : TrajectoryLinearPiece γ horizon) (order : a < b) (contains : Ioc a b ⊆ piece.times) :
    piece.ApproachesTimeFromSide .top a ∧ piece.ApproachesTimeFromSide .bottom b := by
  have atLeft : a ∈ closure (Ioo a b) := by
    rw [closure_Ioo order.ne]
    exact ⟨le_rfl, order.le⟩
  have atRight : b ∈ closure (Ioo a b) := by
    rw [closure_Ioo order.ne]
    exact ⟨order.le, le_rfl⟩
  have leftSubset : Ioo a b ⊆ piece.times ∩ Ioi a :=
    fun _ between => ⟨contains ⟨between.1, between.2.le⟩, between.1⟩
  have rightSubset : Ioo a b ⊆ piece.times ∩ Iio b :=
    fun _ between => ⟨contains ⟨between.1, between.2.le⟩, between.2⟩
  constructor
  · exact closure_mono leftSubset atLeft
  · exact Or.inl (closure_mono rightSubset atRight)

/-- A true participating collision separates its incoming and outgoing
pieces. The zero-time incoming singleton case is included explicitly. -/
theorem TrajectoryLinearPiece.alexander_not_both_sides_of_collision
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {horizon t : ℝ≥0}
    (piece : TrajectoryLinearPiece γ horizon)
    (collision : ParticleParticipatesInCollisionAt ε γ t piece.particle)
    (incoming : piece.ApproachesTimeFromSide .bottom t)
    (outgoing : piece.ApproachesTimeFromSide .top t) : False := by
  obtain ⟨later, laterMem, laterTime⟩ := piece.exists_lt_of_approaches_top outgoing
  apply piece.not_participates_of_times_mem_nhds _ collision
  rcases incoming with approached | ⟨zero, atZero⟩
  · have nonempty : (piece.times ∩ Iio t).Nonempty := by
      by_contra empty
      rw [Set.not_nonempty_iff_eq_empty.mp empty, closure_empty] at approached
      exact Set.notMem_empty _ approached
    obtain ⟨earlier, earlierMem, earlierTime⟩ := nonempty
    exact Filter.mem_of_superset (Ioo_mem_nhds earlierTime laterTime)
      (fun _ between => piece.ordConnected.out earlierMem laterMem
        ⟨between.1.le, between.2.le⟩)
  · subst t
    exact Filter.mem_of_superset (isOpen_Iio.mem_nhds laterTime)
      (fun _ before => piece.ordConnected.out atZero laterMem ⟨zero_le, before.le⟩)

end Boltzmann.Molecule
