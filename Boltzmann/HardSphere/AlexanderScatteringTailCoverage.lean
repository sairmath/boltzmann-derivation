module

public import Boltzmann.HardSphere.AlexanderActualScatteringTails
public import Boltzmann.HardSphere.AlexanderIntegerVelocitySeparation
public import Boltzmann.HardSphere.AlexanderRealTimeBFK

/-!
# Almost-everywhere genuine nondegenerate past and future tails

The actual global BFK bound supplies finite real collision times. One
positive integer then lies strictly beyond every event in BOTH directions.
The proved countable integer-time velocity separation supplies nonzero
relative speeds at these two actual observations. The geometric free-tail
memberships are therefore conclusions, not new regularity premises.

The common AE set precedes quantification over arbitrary original paths.
The actual constructed representative also has these tails. This is a
conull scattering coverage theorem, NOT the local gluing, openness of an
invariant full-flow carrier or a closed-null exceptional-set constructor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set

/-- A finite ACTUAL real collision carrier fits strictly inside one
positive integer window, including the empty carrier. -/
theorem alexander_exists_integer_collisionWindow
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (finite : (realTimeOriginalCollisionTimes ε Γ).Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ t : ℝ, RealTimeOriginalCollisionAt ε Γ t →
      -(n : ℝ) < t ∧ t < (n : ℝ) := by
  obtain ⟨upper, above⟩ := finite.bddAbove
  obtain ⟨lower, below⟩ := finite.bddBelow
  obtain ⟨n, later⟩ := exists_nat_gt (max (max upper (-lower)) 0)
  have positive : (0 : ℝ) < n :=
    (le_max_right (max upper (-lower)) 0).trans_lt later
  have upperBound : upper < (n : ℝ) :=
    ((le_max_left upper (-lower)).trans (le_max_left (max upper (-lower)) 0)).trans_lt later
  have lowerBound : -(n : ℝ) < lower := by
    have bound :=
      ((le_max_right upper (-lower)).trans (le_max_left (max upper (-lower)) 0)).trans_lt later
    linarith
  refine ⟨n, by exact_mod_cast positive, ?_⟩
  intro t collision
  exact ⟨lowerBound.trans_le (below collision), (above collision).trans_lt upperBound⟩

/-- Actual original laws and unordered collision uniqueness DERIVE the
finite window via BFK. Integer velocity separation identifies its two
observations with genuine open future and reversed-past tail cells. -/
theorem RealTimeOriginalHardSphereTrajectory.alexander_exists_integer_scatteringTails
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (positive : 0 < ε)
    (noSimultaneous : RealTimeNoSimultaneousCollisions ε Γ)
    (separated : ∀ n : ℤ, AlexanderDistinctVelocities (Γ (n : ℝ))) :
    ∃ n : ℕ, 0 < n ∧
      (∀ t : ℝ, RealTimeOriginalCollisionAt ε Γ t → -(n : ℝ) < t ∧ t < (n : ℝ)) ∧
      Γ (n : ℝ) ∈ alexanderNondegenerateFreeTailDomain d N ε ∧
      reverseConfigurationVelocities (Γ (-(n : ℝ))) ∈
        alexanderNondegenerateFreeTailDomain d N ε := by
  obtain ⟨n, nonzero, window⟩ := alexander_exists_integer_collisionWindow
    (original.globalCollisionBound_bFK positive noSimultaneous).1
  have futureVelocities : AlexanderDistinctVelocities (Γ (n : ℝ)) := by
    simpa only [Int.cast_natCast] using separated (n : ℤ)
  have pastVelocities : AlexanderDistinctVelocities (Γ (-(n : ℝ))) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using separated (-(n : ℤ))
  refine ⟨n, nonzero, window, ?_, ?_⟩
  · exact original.alexander_mem_futureTail positive
      (fun t after collision => (not_le_of_gt (window t collision).2) after) futureVelocities
  · exact original.alexander_mem_pastTail positive
      (fun t before collision => (not_le_of_gt (window t collision).1) before) pastVelocities

/-- One conull physical initial set works for EVERY genuine original
real-time trajectory. BFK finiteness, velocity nondegeneracy and both
event-free tails are derived; none is an additional AE hypothesis. -/
theorem realTimeOriginalHardSphereTrajectory_scatteringTails_ae
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      ∀ Γ : ℝ → Boltzmann.Configuration d N,
        RealTimeOriginalHardSphereTrajectory ε Γ → Γ 0 = Z →
          ∃ n : ℕ, 0 < n ∧
            (∀ t : ℝ, RealTimeOriginalCollisionAt ε Γ t → -(n : ℝ) < t ∧ t < (n : ℝ)) ∧
            Γ (n : ℝ) ∈ alexanderNondegenerateFreeTailDomain d N ε ∧
            reverseConfigurationVelocities (Γ (-(n : ℝ))) ∈
              alexanderNondegenerateFreeTailDomain d N ε := by
  filter_upwards [realTimeOriginalHardSphereTrajectory_collision_properties_ae
    (N := N) dimension positive,
    realTimeOriginalHardSphereTrajectory_integer_distinctVelocities_ae (N := N) dimension positive]
    with Z collisions velocities
  intro Γ original initial
  exact original.alexander_exists_integer_scatteringTails positive
    (collisions Γ original initial).1 (velocities Γ original initial)

/-- The SAME actual constructed flow has the two geometric tails almost
everywhere. The stationary exceptional fallback is not certified. -/
theorem alexanderOriginalRealTimeFlow_scatteringTails_ae
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      ∃ n : ℕ, 0 < n ∧
        (∀ t : ℝ, RealTimeOriginalCollisionAt ε
          (fun s => alexanderOriginalRealTimeFlow positive s Z) t →
            -(n : ℝ) < t ∧ t < (n : ℝ)) ∧
        alexanderOriginalRealTimeFlow positive (n : ℝ) Z ∈
          alexanderNondegenerateFreeTailDomain d N ε ∧
        reverseConfigurationVelocities (alexanderOriginalRealTimeFlow positive (-(n : ℝ)) Z) ∈
          alexanderNondegenerateFreeTailDomain d N ε := by
  filter_upwards [alexanderOriginalRealTimeFlow_original_ae (N := N) dimension positive,
    realTimeOriginalHardSphereTrajectory_scatteringTails_ae (N := N) dimension positive]
    with Z original tails
  exact tails (fun t => alexanderOriginalRealTimeFlow positive t Z) original
    (alexanderOriginalRealTimeFlow_zero positive Z)

end Boltzmann.HardSphere
