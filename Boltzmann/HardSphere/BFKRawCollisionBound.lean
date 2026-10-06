module

public import Boltzmann.HardSphere.BFKRawTrajectoryExtraction
public import Boltzmann.HardSphere.BFKCollisionBound
public import Boltzmann.HardSphere.BFKCollisionSet

/-!
# BFK bounds for the existing raw-trajectory API

Every finite regular horizon is extracted from its actual collision times,
then bounded by the proved finite physical-path theorem. Uniformity of that
bound gives a finite global collision set for a trajectory regular on all
finite horizons. Local finiteness remains explicit, as supplied by the
regular-dynamics input; no collision-count estimate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped NNReal

/-- The actual Definition 3.7 collision count on a finite regular horizon
satisfies the exact numerical BFK bound. -/
theorem RegularTrajectoryOn.collisionCount_le_bFKCollisionBound {d N : ℕ}
    {ε : ℝ} {γ : RawTrajectory d N} {T : ℝ≥0}
    (regular : RegularTrajectoryOn ε γ T) (hε : 0 < ε)
    (hfree : FreeFlightTrajectory ε γ) :
    (regular.collisionCount : ℝ) ≤ bFKCollisionBound N := by
  by_cases hn : 0 < regular.collisionTimeFinset.card
  · obtain ⟨p, hcount, _⟩ := BFK.exists_physicalFiniteTrajectory_of_regular regular hfree hn
    rw [← hcount]
    exact p.collisionCount_le_bFKCollisionBound hε
  · have hzero : regular.collisionCount = 0 := by
      rw [regular.collisionCount_eq_card]
      omega
    simpa only [hzero, Nat.cast_zero] using bFKCollisionBound_nonneg N

/-- Existing admissible exact free-flight trajectories that are regular on
every finite horizon satisfy the global BFK collision bound. Global
finiteness is proved from the uniform numerical estimate. -/
theorem satisfiesBFKCollisionBound_of_freeFlight_regular {d N : ℕ}
    {ε : ℝ} {γ : RawTrajectory d N} (hε : 0 < ε)
    (hfree : FreeFlightTrajectory ε γ)
    (regular : ∀ T : ℝ≥0, RegularTrajectoryOn ε γ T) :
    SatisfiesBFKCollisionBound ε γ := by
  exact globalCollisionBound_of_uniform_horizon_bounds (regular 0).admissible regular
    (fun T => (regular T).collisionCount_le_bFKCollisionBound hε hfree)

end Boltzmann.HardSphere
