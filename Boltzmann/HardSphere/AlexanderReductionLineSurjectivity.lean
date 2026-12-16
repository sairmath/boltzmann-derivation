module

public import Boltzmann.HardSphere.AlexanderReductionLineParticles
public import Mathlib.Order.Interval.Set.OrdConnectedComponent

/-!
# Every physical particle is represented by a reduction line

For any raw trajectory, fix one particle's phase at time zero. Take the
order-connected component of zero in the set where the trajectory agrees
with that exact free flight. This is an actual global maximal linear piece:
any extension contains zero, so its velocity and affine intercept must agree.
Its closure meets every nonnegative reduction horizon at zero.

The genuine segment/piece equivalence therefore represents every physical
particle, and the already descended line-particle map is surjective. No
maximal-piece existence or surjectivity premise is added to the reduction.
Injectivity, endpoint commutation and source bond-rank comparison are separate
obligations; equal cardinalities are not used to identify lines.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open Set
open scoped NNReal

/-- Every particle of any raw trajectory belongs at time zero to an actual
global maximal free-flight piece whose closure meets the chosen horizon. -/
theorem alexander_exists_maximalTrajectoryLinearPiece_at_zero
    {d N : ℕ} (γ : RawTrajectory d N) (horizon : ℝ≥0) (p : Fin N) :
    ∃ piece : MaximalTrajectoryLinearPiece γ horizon,
      piece.1.particle = p ∧ 0 ∈ piece.1.times := by
  let aligned : Set ℝ≥0 := {t |
    trajectoryPosition γ p t = trajectoryPosition γ p 0 + (t : ℝ) • trajectoryVelocity γ p 0 ∧
      trajectoryVelocity γ p t = trajectoryVelocity γ p 0}
  have zeroAligned : 0 ∈ aligned := by simp [aligned]
  have zeroIn : 0 ∈ ordConnectedComponent aligned 0 :=
    self_mem_ordConnectedComponent.mpr zeroAligned
  let piece : TrajectoryLinearPiece γ horizon :=
    { particle := p
      times := ordConnectedComponent aligned 0
      nonempty := ⟨0, zeroIn⟩
      ordConnected := inferInstance
      closureMeetsHorizon := ⟨0, subset_closure zeroIn, le_rfl, zero_le⟩
      freeFlight := ⟨trajectoryPosition γ p 0, trajectoryVelocity γ p 0,
        fun _ ht => (ordConnectedComponent_subset ht).1,
        fun _ ht => (ordConnectedComponent_subset ht).2⟩ }
  have maximal : piece.IsMaximal := by
    rw [TrajectoryLinearPiece.isMaximal_iff]
    intro larger contained
    have owner : p = larger.particle := contained.1
    have zeroLarger : 0 ∈ larger.times := contained.2 zeroIn
    have flight : ParticleFreeFlightOn γ p larger.times := by
      rw [owner]
      exact larger.freeFlight
    obtain ⟨x, v, position, velocity⟩ := flight
    have initialPosition := position zeroLarger
    simp only [NNReal.coe_zero, zero_smul, add_zero] at initialPosition
    have initialVelocity : trajectoryVelocity γ p 0 = v := velocity zeroLarger
    rw [← initialPosition, ← initialVelocity] at position
    rw [← initialVelocity] at velocity
    have subset : larger.times ⊆ aligned := by
      intro t ht
      exact ⟨position ht, velocity ht⟩
    letI := larger.ordConnected
    exact subset_ordConnectedComponent zeroLarger subset
  exact ⟨⟨piece, maximal⟩, rfl, zeroIn⟩

/-- A source reduction's line map covers every actual physical particle. -/
theorem TopologicalReduction.lineParticle_surjective
    {d N : ℕ} {data : MoleculeData} {ε : ℝ} {γ : RawTrajectory d N} {τ : ℝ≥0}
    (reduction : TopologicalReduction data ε γ τ) :
    Function.Surjective reduction.lineParticle := by
  intro p
  obtain ⟨piece, particle, _zero⟩ :=
    alexander_exists_maximalTrajectoryLinearPiece_at_zero γ (reductionHorizon data τ) p
  obtain ⟨line, owner⟩ := reduction.exists_lineParticle_eq_of_maximalPiece piece
  exact ⟨line, owner.trans particle⟩

/-- The particle count cannot exceed the line count, as a consequence of
the proved physical surjection, not a substitute for a missing bijection. -/
theorem TopologicalReduction.card_particles_le_card_lines
    {d N : ℕ} {data : MoleculeData} {ε : ℝ} {γ : RawTrajectory d N} {τ : ℝ≥0}
    (reduction : TopologicalReduction data ε γ τ) :
    N ≤ Fintype.card data.incidence.Line := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_surjective reduction.lineParticle reduction.lineParticle_surjective

end Boltzmann.Molecule
