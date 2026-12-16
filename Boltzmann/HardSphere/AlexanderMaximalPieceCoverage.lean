module

public import Boltzmann.HardSphere.AlexanderReductionLineParticles
public import Boltzmann.Molecule.TrajectoryPieceUniqueness
public import Mathlib.Order.Interval.Set.OrdConnectedComponent

/-!
# Actual maximal pieces cover every physical observation

Fix the literal phase of one particle at an observation inside the horizon.
The order-connected component of that time in its affine-agreement locus is
a GLOBAL maximal free-flight piece. A putative extension contains the same
observation, which pins both velocity and affine intercept. Shared-time
uniqueness then makes this a genuine unique piece, not a chosen subinterval.

The reduction's true segment/piece equivalence pulls existence and uniqueness
back to a represented segment. This is pointwise incoming-value coverage;
outgoing endpoint germs are still retained by the full piece carrier and are
not identified with the incoming piece merely because their closures touch.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open Set
open scoped NNReal

/-- Every particle at every observation within the horizon belongs to an
actual global maximal piece, without a regularity or enumeration premise. -/
theorem alexander_exists_maximalTrajectoryLinearPiece_at
    {d N : ℕ} (γ : RawTrajectory d N) (horizon : ℝ≥0) (p : Fin N)
    (t : ℝ≥0) (within : t ≤ horizon) :
    ∃ piece : MaximalTrajectoryLinearPiece γ horizon,
      piece.1.particle = p ∧ t ∈ piece.1.times := by
  let intercept := trajectoryPosition γ p t - (t : ℝ) • trajectoryVelocity γ p t
  let aligned : Set ℝ≥0 := {s |
    trajectoryPosition γ p s = intercept + (s : ℝ) • trajectoryVelocity γ p t ∧
      trajectoryVelocity γ p s = trajectoryVelocity γ p t}
  have timeAligned : t ∈ aligned := by simp [aligned, intercept]
  have timeIn : t ∈ ordConnectedComponent aligned t :=
    self_mem_ordConnectedComponent.mpr timeAligned
  let piece : TrajectoryLinearPiece γ horizon :=
    { particle := p
      times := ordConnectedComponent aligned t
      nonempty := ⟨t, timeIn⟩
      ordConnected := inferInstance
      closureMeetsHorizon := ⟨t, subset_closure timeIn, zero_le, within⟩
      freeFlight := ⟨intercept, trajectoryVelocity γ p t,
        fun _ hs => (ordConnectedComponent_subset hs).1,
        fun _ hs => (ordConnectedComponent_subset hs).2⟩ }
  have maximal : piece.IsMaximal := by
    rw [TrajectoryLinearPiece.isMaximal_iff]
    intro larger contained
    have owner : p = larger.particle := contained.1
    have timeLarger : t ∈ larger.times := contained.2 timeIn
    have flight : ParticleFreeFlightOn γ p larger.times := by
      rw [owner]
      exact larger.freeFlight
    obtain ⟨x, v, position, velocity⟩ := flight
    have fixedVelocity : trajectoryVelocity γ p t = v := velocity timeLarger
    rw [← fixedVelocity] at position velocity
    have fixedPosition : x = intercept := by
      apply add_right_cancel (b := (t : ℝ) • trajectoryVelocity γ p t)
      exact (position timeLarger).symm.trans timeAligned.1
    rw [fixedPosition] at position
    have subset : larger.times ⊆ aligned := by
      intro s hs
      exact ⟨position hs, velocity hs⟩
    letI := larger.ordConnected
    exact subset_ordConnectedComponent timeLarger subset
  exact ⟨⟨piece, maximal⟩, rfl, timeIn⟩

/-- The piece containing a fixed particle's literal phase is genuinely unique. -/
theorem alexander_existsUnique_maximalTrajectoryLinearPiece_at
    {d N : ℕ} (γ : RawTrajectory d N) (horizon : ℝ≥0) (p : Fin N)
    (t : ℝ≥0) (within : t ≤ horizon) :
    ∃! piece : MaximalTrajectoryLinearPiece γ horizon,
      piece.1.particle = p ∧ t ∈ piece.1.times := by
  obtain ⟨piece, particle, member⟩ :=
    alexander_exists_maximalTrajectoryLinearPiece_at γ horizon p t within
  refine ⟨piece, ⟨particle, member⟩, ?_⟩
  intro other condition
  exact maximalTrajectoryLinearPiece_eq_of_mem other piece
    (condition.1.trans particle.symm) condition.2 member

/-- Every physical observation is represented by exactly one genuine segment. -/
theorem TopologicalReduction.existsUnique_segment_at_particle_time
    {d N : ℕ} {data : MoleculeData} {ε : ℝ} {γ : RawTrajectory d N} {τ : ℝ≥0}
    (reduction : TopologicalReduction data ε γ τ) (p : Fin N)
    (t : ℝ≥0) (within : t ≤ reductionHorizon data τ) :
    ∃! segment : data.incidence.MaximalOvSegment,
      (reduction.segmentPieceEquiv segment).1.particle = p ∧
        t ∈ (reduction.segmentPieceEquiv segment).1.times := by
  obtain ⟨piece, condition, unique⟩ :=
    alexander_existsUnique_maximalTrajectoryLinearPiece_at γ (reductionHorizon data τ) p t within
  obtain ⟨segment, rfl⟩ := reduction.segmentPieceEquiv.surjective piece
  refine ⟨segment, condition, ?_⟩
  intro other otherCondition
  exact reduction.segmentPieceEquiv.injective (unique _ otherCondition)

/-- A physical observation has a represented edge on a line with the exact
particle label; no particle-label surjectivity premise is used. -/
theorem TopologicalReduction.exists_edge_at_particle_time
    {d N : ℕ} {data : MoleculeData} {ε : ℝ} {γ : RawTrajectory d N} {τ : ℝ≥0}
    (reduction : TopologicalReduction data ε γ τ) (p : Fin N)
    (t : ℝ≥0) (within : t ≤ reductionHorizon data τ) :
    ∃ edge : data.incidence.Edge,
      reduction.lineParticle (data.incidence.lineOfEdge edge) = p ∧
        t ∈ (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.times := by
  obtain ⟨segment, condition, _unique⟩ :=
    reduction.existsUnique_segment_at_particle_time p t within
  obtain ⟨edge, member⟩ := segment.nonempty
  have segmentEq : data.incidence.maximalOvSegmentOf edge = segment :=
    (data.incidence.existsUnique_maximalOvSegment edge).unique
      (data.incidence.mem_maximalOvSegmentOf edge) member
  refine ⟨edge, (reduction.lineParticle_eq_pieceParticle_of_mem segment edge member).trans
    condition.1, ?_⟩
  rw [segmentEq]
  exact condition.2

end Boltzmann.Molecule
