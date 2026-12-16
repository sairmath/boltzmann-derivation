module

public import Boltzmann.HardSphere.AlexanderIncomingScatteringFlow
public import Boltzmann.HardSphere.BFKRealTimeCollisionBound

/-!
# Construction of the existing ordinary Alexander/BFK consumer input

This module inhabits the UNCHANGED OriginalHardSphereRegularityInput. The
single exceptional set is explicitly closed and null in raw ambient phase
space, and contained in nonoverlap. The actual flow restricts to Borel
equivalences of its literal complement with exact group and volume laws.
Every regular phase follows a genuine original, unique among all originals,
with no simultaneous unordered collisions and the proved numerical BFK bound.

Only finite Euclidean dimension at least two and positive diameter enter the
fixed-parameter constructor. It does not postulate an external certificate.
Collision-quotient smoothness is separate from this existing interface, and
the source correspondence for prescribed/truncated dynamics is not claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open scoped NNReal

/-- The nonnegative-time trajectory of the SAME raw measurable flow
is a literal original and is globally nonsimultaneous. Pointwise whole-real
uniqueness identifies it with the constructed scattering original, retaining
a possible collision at time zero and its incoming phase value. -/
theorem alexanderIncomingScatteringFlow_trajectory_original_and_noSimultaneous
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε)
    (Z : OriginalRegularConfiguration d N ε (alexanderIncomingScatteringExceptionalSet positive)) :
    OriginalHardSphereTrajectory ε Z.1
        (regularFlowTrajectory
          (fun t : ℝ≥0 => alexanderIncomingScatteringRealTimeMeasurableEquiv dimension positive t) Z) ∧
      NoSimultaneousCollisions ε
        (regularFlowTrajectory
          (fun t : ℝ≥0 => alexanderIncomingScatteringRealTimeMeasurableEquiv dimension positive t) Z) := by
  obtain ⟨Γ, original, unique, initial⟩ :=
    exists_original_of_mem_incomingScatteringRegularSet positive Z.2
  have same : regularFlowTrajectory
      (fun t : ℝ≥0 => alexanderIncomingScatteringRealTimeMeasurableEquiv dimension positive t) Z =
      realTimeTrajectoryRestrictFrom Γ 0 := by
    funext t
    change alexanderOriginalRealTimeFlow positive t Z.1 = Γ (0 + (t : ℝ))
    rw [zero_add, ← initial, original.rawFlow_eq positive t]
  rw [same]
  exact ⟨by simpa only [initial] using original.restrictFrom 0,
    original.noSimultaneousCollisions_restrictFrom unique 0⟩

/-- Explicit construction of every field of the existing original-flow
certificate, with the single raw closed null exceptional set and unchanged
regular-subtype measure. No existence, count, uniqueness, measurability or
volume certificate is an input. The finite label set may even be empty. -/
def alexanderOriginalHardSphereFlowCertificate
    (d N : ℕ) (ε : ℝ) (dimension : 2 ≤ d) (positive : 0 < ε) :
    OriginalHardSphereFlowCertificate d N ε (bFKCollisionBound N) where
  dimension_at_least_two := dimension
  diameter_positive := positive
  exceptional := alexanderIncomingScatteringExceptionalSet positive
  exceptional_subset_nonoverlap := alexanderIncomingScatteringExceptionalSet_subset_nonoverlap positive
  exceptional_closed := isClosed_alexanderIncomingScatteringExceptionalSet dimension positive
  exceptional_null := volume_alexanderIncomingScatteringExceptionalSet dimension positive
  flow t := alexanderIncomingScatteringRealTimeMeasurableEquiv dimension positive t
  flow_zero := alexanderIncomingScatteringRealTimeMeasurableEquiv_zero dimension positive
  flow_add t s Z := by
    rw [NNReal.coe_add, add_comm (t : ℝ) (s : ℝ)]
    exact alexanderIncomingScatteringRealTimeMeasurableEquiv_add dimension positive s t Z
  measurePreserving_flow t := measurePreserving_alexanderIncomingScatteringRealTimeEquiv dimension positive t
  trajectory_is_original Z :=
    (alexanderIncomingScatteringFlow_trajectory_original_and_noSimultaneous dimension positive Z).1
  trajectory_unique Z _γ original := original.trajectory_eq
    (alexanderIncomingScatteringFlow_trajectory_original_and_noSimultaneous dimension positive Z).1 positive
  noSimultaneousCollisions Z :=
    (alexanderIncomingScatteringFlow_trajectory_original_and_noSimultaneous dimension positive Z).2
  collisionBound Z := by
    have laws := alexanderIncomingScatteringFlow_trajectory_original_and_noSimultaneous dimension positive Z
    exact laws.1.originalGlobalCollisionBound_bFK_of_noSimultaneous positive laws.2

/-- The existing paper-facing ordinary Alexander/BFK input is now
CONSTRUCTED, not assumed. Its uniform bound is the proved BFK constant;
each positive diameter has the explicit closed null raw exceptional set.
The existing consumer retains its positive-particle and Euclidean hypotheses. -/
def alexanderOriginalHardSphereRegularityInput : OriginalHardSphereRegularityInput where
  collisionBound _d N := bFKCollisionBound N
  collisionBound_nonnegative _d N := bFKCollisionBound_nonneg N
  certificate d N ε dimension positive _particles :=
    alexanderOriginalHardSphereFlowCertificate d N ε dimension positive

end Boltzmann.HardSphere
