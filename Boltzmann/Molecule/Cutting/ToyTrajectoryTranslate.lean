module

public import Boltzmann.Molecule.TopologicalReduction

/-!
# Spatial translation of the original raw trajectory

A common constant position shift preserves the original particle identities,
velocity paths, one-sided collision law, free flight, local admissibility,
and configuration non-overlap. Only positions are changed. No molecule
reduction, support, or new event predicate is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Filter
open scoped NNReal

noncomputable section

/-- A common spatial translation of the original phase-valued trajectory. -/
def toyTrajectoryTranslate {d N : ℕ} (shift : Position d)
    (gamma : RawTrajectory d N) : RawTrajectory d N :=
  fun time particle => (position (gamma time particle) + shift, velocity (gamma time particle))

/-- The original position path is translated by the supplied constant. -/
@[simp] theorem toyTrajectoryTranslate_position {d N : ℕ} (shift : Position d)
    (gamma : RawTrajectory d N) (particle : Fin N) (time : ℝ≥0) :
    trajectoryPosition (toyTrajectoryTranslate shift gamma) particle time =
      trajectoryPosition gamma particle time + shift := rfl

/-- The original velocity path, including its incoming event value, is unchanged. -/
@[simp] theorem toyTrajectoryTranslate_velocity {d N : ℕ} (shift : Position d)
    (gamma : RawTrajectory d N) (particle : Fin N) :
    trajectoryVelocity (toyTrajectoryTranslate shift gamma) particle =
      trajectoryVelocity gamma particle := rfl

private theorem translate_neg {d N : ℕ} (shift : Position d)
    (gamma : RawTrajectory d N) :
    toyTrajectoryTranslate (-shift) (toyTrajectoryTranslate shift gamma) = gamma := by
  funext time particle
  apply Prod.ext <;> simp [toyTrajectoryTranslate, position, velocity]

private theorem freeFlight_translate {d N : ℕ} (shift : Position d)
    (gamma : RawTrajectory d N) (particle : Fin N) (times : Set ℝ≥0)
    (h : ParticleFreeFlightOn gamma particle times) :
    ParticleFreeFlightOn (toyTrajectoryTranslate shift gamma) particle times := by
  obtain ⟨initial, speed, hposition, hvelocity⟩ := h
  refine ⟨initial + shift, speed, ?_, hvelocity⟩
  intro time htime
  rw [toyTrajectoryTranslate_position, hposition htime]
  simp only [add_assoc, add_comm]

/-- The actual free-flight law is invariant on the same original time set. -/
theorem toyTrajectoryTranslate_freeFlight_iff {d N : ℕ} (shift : Position d)
    (gamma : RawTrajectory d N) (particle : Fin N) (times : Set ℝ≥0) :
    ParticleFreeFlightOn (toyTrajectoryTranslate shift gamma) particle times ↔
      ParticleFreeFlightOn gamma particle times := by
  constructor
  · intro h
    simpa only [translate_neg] using
      freeFlight_translate (-shift) (toyTrajectoryTranslate shift gamma) particle times h
  · exact freeFlight_translate shift gamma particle times

private theorem outgoing_translate {d N : ℕ} (shift : Position d)
    (gamma : RawTrajectory d N) (first second : Fin N) (time : ℝ≥0)
    (phases : PhasePoint d × PhasePoint d)
    (h : HasOutgoingPhasePairAt gamma first second time phases) :
    HasOutgoingPhasePairAt (toyTrajectoryTranslate shift gamma) first second time
      (phases + ((shift, 0), (shift, 0))) := by
  simpa [HasOutgoingPhasePairAt, toyTrajectoryTranslate, position, velocity, Prod.add_def]
    using h.add_const ((shift, 0), (shift, 0))

private theorem collision_translate {d N : ℕ} (shift : Position d)
    (gamma : RawTrajectory d N) (epsilon : ℝ) (time : ℝ≥0)
    (first second : Fin N) (normal : Velocity d)
    (h : CollisionAtPair epsilon gamma time first second normal) :
    CollisionAtPair epsilon (toyTrajectoryTranslate shift gamma) time first second normal := by
  refine ⟨?_, ⟨h.discontinuities.distinct, h.discontinuities.first,
    h.discontinuities.second, h.discontinuities.only⟩, ?_⟩
  · simpa [PrecollisionalAt, PrecollisionalAtNormal, ContactAtNormal,
      toyTrajectoryTranslate, position, velocity, add_sub_add_right_eq_sub] using h.precollisional
  · have hout := outgoing_translate shift gamma first second time
      (phaseCollisionMap (gamma time first) (gamma time second) normal) h.outgoing
    simpa [phaseCollisionMap, toyTrajectoryTranslate, position, velocity, Prod.add_def] using hout

/-- The original ordered collision witness is preserved, with exactly the
same particles, time, and oriented normal in both directions. -/
theorem toyTrajectoryTranslate_collisionAtPair_iff {d N : ℕ} (shift : Position d)
    (gamma : RawTrajectory d N) (epsilon : ℝ) (time : ℝ≥0)
    (first second : Fin N) (normal : Velocity d) :
    CollisionAtPair epsilon (toyTrajectoryTranslate shift gamma) time first second normal ↔
      CollisionAtPair epsilon gamma time first second normal := by
  constructor
  · intro h
    simpa only [translate_neg] using
      collision_translate (-shift) (toyTrajectoryTranslate shift gamma)
        epsilon time first second normal h
  · exact collision_translate shift gamma epsilon time first second normal

private theorem admissibleOn_translate {d N : ℕ} (shift : Position d)
    (gamma : RawTrajectory d N) (epsilon : ℝ) (times : Set ℝ≥0)
    (h : AdmissibleTrajectoryOn epsilon gamma times) :
    AdmissibleTrajectoryOn epsilon (toyTrajectoryTranslate shift gamma) times where
  piecewiseAffine particle := by
    obtain ⟨breaks, hdiscrete, hflight⟩ := h.piecewiseAffine particle
    refine ⟨breaks, hdiscrete, ?_⟩
    intro a b ha hb hab hbreaks
    exact freeFlight_translate shift gamma particle _ (hflight a b ha hb hab hbreaks)
  positionContinuous particle := (h.positionContinuous particle).add_const shift
  velocityLeftContinuous := h.velocityLeftContinuous
  discontinuityTimesDiscrete := h.discontinuityTimesDiscrete
  collisionLaw htime hdiscontinuous := by
    obtain ⟨first, second, normal, hcollision⟩ := h.collisionLaw htime hdiscontinuous
    exact ⟨first, second, normal, collision_translate shift gamma epsilon _ _ _ _ hcollision⟩

/-- Local admissibility is invariant on the same original time carrier,
including the original global one-sided collision germs at its boundary. -/
theorem toyTrajectoryTranslate_admissibleOn_iff {d N : ℕ} (shift : Position d)
    (gamma : RawTrajectory d N) (epsilon : ℝ) (times : Set ℝ≥0) :
    AdmissibleTrajectoryOn epsilon (toyTrajectoryTranslate shift gamma) times ↔
      AdmissibleTrajectoryOn epsilon gamma times := by
  constructor
  · intro h
    simpa only [translate_neg] using
      admissibleOn_translate (-shift) (toyTrajectoryTranslate shift gamma) epsilon times h
  · exact admissibleOn_translate shift gamma epsilon times

/-- Pairwise configuration non-overlap is unchanged at each original time. -/
theorem toyTrajectoryTranslate_nonoverlap_iff {d N : ℕ} (shift : Position d)
    (gamma : RawTrajectory d N) (epsilon : ℝ) (time : ℝ≥0) :
    Nonoverlap epsilon (toyTrajectoryTranslate shift gamma time) ↔
      Nonoverlap epsilon (gamma time) := by
  simp only [Nonoverlap, toyTrajectoryTranslate, position, dist_add_right]

end

end Boltzmann.Molecule
