module

public import Boltzmann.HardSphere.BFKRealTimeCollisionBound

/-!
# Real-time event uniqueness from the integer-starting suffixes

The countable family of genuine restrictions starting at negative integers
covers every real observation time. Actual collision correspondence keeps
the ordered labels, normal and incoming endpoint values, so unordered-pair
uniqueness on these suffixes implies uniqueness on the whole real line.
No cardinality argument or extra physical certificate is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open scoped NNReal

/-- Unordered event-pair uniqueness on every actual suffix beginning at a
negative integer implies that same physical property at every real time.
The suffix observation may equal zero, retaining its incoming event value. -/
theorem RealTimeOriginalHardSphereTrajectory.noSimultaneousCollisions_of_nat_restrictFrom
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ)
    (suffixes : ∀ n : ℕ,
      NoSimultaneousCollisions ε (realTimeTrajectoryRestrictFrom Γ (-(n : ℝ)))) :
    RealTimeNoSimultaneousCollisions ε Γ := by
  intro t i j k l ω ω' first second
  obtain ⟨n, later⟩ := exists_nat_ge (-t)
  let u : ℝ≥0 := ⟨t + (n : ℝ), by linarith⟩
  have translated : -(n : ℝ) + (u : ℝ) = t := by
    change -(n : ℝ) + (t + (n : ℝ)) = t
    ring
  have firstSuffix : OriginalCollisionAtPair ε
      (realTimeTrajectoryRestrictFrom Γ (-(n : ℝ))) u i j ω := by
    apply (original.collisionAtPair_restrictFrom_iff (-(n : ℝ)) u).mpr
    simpa only [translated] using first
  have secondSuffix : OriginalCollisionAtPair ε
      (realTimeTrajectoryRestrictFrom Γ (-(n : ℝ))) u k l ω' := by
    apply (original.collisionAtPair_restrictFrom_iff (-(n : ℝ)) u).mpr
    simpa only [translated] using second
  exact suffixes n firstSuffix secondSuffix

/-- The whole real-time no-simultaneity property is exactly its countable
family of genuine negative-integer suffix properties. This kernel imposes
no diameter or dimension restriction beyond its literal trajectory input. -/
theorem RealTimeOriginalHardSphereTrajectory.noSimultaneousCollisions_iff_nat_restrictFrom
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) :
    RealTimeNoSimultaneousCollisions ε Γ ↔
      ∀ n : ℕ, NoSimultaneousCollisions ε
        (realTimeTrajectoryRestrictFrom Γ (-(n : ℝ))) :=
  ⟨fun allReal n => original.noSimultaneousCollisions_restrictFrom allReal (-(n : ℝ)),
    original.noSimultaneousCollisions_of_nat_restrictFrom⟩

end Boltzmann.HardSphere
