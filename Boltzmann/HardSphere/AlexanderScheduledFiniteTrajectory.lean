module

public import Boltzmann.HardSphere.AlexanderFiniteTrajectoryPointwise

/-!
# A scheduled modified certificate constructed from finite physical data

The fixed physical path gives a time-only unordered-pair schedule. Its
already proved collision laws and pointwise free flight construct an actual
Definition 3.15 certificate for that schedule. The governing function ignores
the input history; it never inspects an extension of that history.

This realizes explicit examples. It neither certifies the truncated rule
nor asserts total existence on singular initial states. Euclidean dimension
at least two and positive physical diameter remain explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Classical

namespace Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory

variable {N d : ℕ} {epsilon : ℝ}

/-- The fixed actual path determines a time-only schedule on unordered
pairs. No candidate history supplies any future information to this rule. -/
def scheduledGoverningProperty (path : PhysicalFiniteTrajectory N d epsilon) :
    ModifiedGoverningProperty d N epsilon :=
  fun t _history pair => decide (ParticlePairCollisionAt epsilon path.rawTrajectory t pair)

/-- Genuine finite reflection data construct a modified certificate for
their fixed schedule, using the exact collision iff and pointwise equation.
This certificate is NOT for an independently chosen truncation rule. -/
def scheduledCertificate (path : PhysicalFiniteTrajectory N d epsilon)
    (dimension : 2 ≤ d) (diameter : 0 < epsilon) :
    ModifiedDynamicsCertificate epsilon path.scheduledGoverningProperty (path.rawTrajectory 0) where
  dimension_at_least_two := dimension
  diameter_positive := diameter
  trajectory := path.rawTrajectory
  admissible := path.rawTrajectory_admissible
  initial := rfl
  collision_iff_enabled t pair := by
    change ParticlePairCollisionAt epsilon path.rawTrajectory t pair ↔
      ParticlePairPrecollisionalAt epsilon path.rawTrajectory t pair ∧
        decide (ParticlePairCollisionAt epsilon path.rawTrajectory t pair) = true
    rw [decide_eq_true_eq]
    exact ⟨fun event => ⟨event.precollisional, event⟩, And.right⟩
  freeFlight i t notEnabled := by
    apply path.rawTrajectory_modifiedFreeFlightAt i t
    rintro ⟨j, normal, event⟩
    apply notEnabled
    have unordered := (particlePairCollisionAt_distinctParticlePair_iff event.precollisional.1).mpr
      ⟨normal, event⟩
    exact ⟨j, event.precollisional.1, unordered.precollisional, by
      change decide (ParticlePairCollisionAt epsilon path.rawTrajectory t _) = true
      exact decide_eq_true unordered⟩

end Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory
