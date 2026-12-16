module

public import Boltzmann.HardSphere.AlexanderScatteringTimeShift
public import Boltzmann.HardSphere.AlexanderScatteringQuotientRealization

/-!
# Invariance of the same scattering domain under all real times

Actual incoming uniqueness identifies the existing quotient action with
every genuine whole-real original through its initial representative.
Enlarging the physical free cuts then proves invariance of the SAME open
scattering domain for every real shift. Neither integer-time invariance
nor membership in a larger invariant carrier substitutes for this result.
The domain still permits disjoint simultaneous matching collisions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set

/-- The actual quotient flow agrees with ANY literal original through
the displayed incoming representative, at every real observation time. -/
theorem RealTimeOriginalHardSphereTrajectory.quotientFlow_eq
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (positive : 0 < ε)
    (z : AlexanderOrdinaryConfiguration d N ε) (initial : Γ 0 = z.1.1) (t : ℝ) :
    alexanderCollisionQuotientRealTimeFlow positive t (alexanderCollisionQuotientMk positive z) =
      original.alexanderCollisionQuotientTrajectory positive t := by
  let Z : alexanderOriginalInvariantCarrier d N ε :=
    ⟨Γ 0, original.mem_alexanderOriginalInvariantCarrier positive 0⟩
  have initialClass : alexanderInvariantCoreQuotientProjection positive Z =
      alexanderCollisionQuotientMk positive z := by
    apply congrArg (alexanderCollisionQuotientMk positive)
    apply Subtype.ext
    apply Subtype.ext
    exact initial
  have same := original.trajectory_eq_of_eq_at
    (alexanderOriginalRealTimeTrajectory_spec positive Z) positive 0
    (alexanderOriginalRealTimeTrajectory_zero positive Z).symm
  rw [← initialClass, alexanderCollisionQuotientRealTimeFlow_physicalValue]
  apply congrArg (alexanderCollisionQuotientMk positive)
  apply Subtype.ext
  apply Subtype.ext
  exact (congrFun same t).symm

/-- Every real shift preserves the original open scattering domain.
The shifted physical path and its new integer cuts are constructed. -/
theorem alexanderScatteringQuotientDomain_mapsTo
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (t : ℝ) :
    MapsTo (alexanderCollisionQuotientRealTimeFlow (N := N) positive t)
      (alexanderScatteringQuotientDomain dimension positive)
      (alexanderScatteringQuotientDomain dimension positive) := by
  intro q member
  obtain ⟨Γ, original, z, initial, represents, n, nonzero, future, past⟩ :=
    exists_realTimeOriginal_of_mem_scatteringQuotientDomain dimension positive member
  obtain ⟨m, positiveM, newFuture, newPast⟩ :=
    original.exists_integer_scatteringTails_at positive n nonzero future past t
  rw [← represents, original.quotientFlow_eq positive z initial t]
  exact mem_scatteringQuotientDomain_of_realTimeOriginal dimension positive
    (original.translateTime t) (original.alexanderOrdinaryConfigurationAt positive t)
    (by change Γ (t + 0) = Γ t; rw [add_zero]) m positiveM newFuture newPast

/-- Membership is preserved in BOTH directions by the same real-time
action, using its genuine negative-time inverse. -/
theorem mem_scatteringQuotientDomain_flow_iff
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (t : ℝ)
    (q : AlexanderCollisionQuotient d N ε positive) :
    alexanderCollisionQuotientRealTimeFlow positive t q ∈
        alexanderScatteringQuotientDomain dimension positive ↔
      q ∈ alexanderScatteringQuotientDomain dimension positive := by
  constructor
  · intro member
    have backwards := alexanderScatteringQuotientDomain_mapsTo dimension positive (-t) member
    rwa [alexanderCollisionQuotientRealTimeFlow_neg_apply] at backwards
  · intro member
    exact alexanderScatteringQuotientDomain_mapsTo dimension positive t member

/-- The exact invariant preimage identity, on the full quotient and
with the unchanged scattering carrier on both sides. -/
theorem preimage_scatteringQuotientDomain_flow
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (t : ℝ) :
    alexanderCollisionQuotientRealTimeFlow (N := N) positive t ⁻¹'
        alexanderScatteringQuotientDomain dimension positive =
      alexanderScatteringQuotientDomain dimension positive := by
  ext q
  exact mem_scatteringQuotientDomain_flow_iff dimension positive t q

/-- Every point of the same scattering domain is attained by the
restricted physical action; this is not a cardinality argument. -/
theorem image_scatteringQuotientDomain_flow
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (t : ℝ) :
    alexanderCollisionQuotientRealTimeFlow (N := N) positive t ''
        alexanderScatteringQuotientDomain dimension positive =
      alexanderScatteringQuotientDomain dimension positive := by
  apply Subset.antisymm
  · exact (alexanderScatteringQuotientDomain_mapsTo dimension positive t).image_subset
  · intro q member
    refine ⟨alexanderCollisionQuotientRealTimeFlow positive (-t) q,
      alexanderScatteringQuotientDomain_mapsTo dimension positive (-t) member, ?_⟩
    simpa only [neg_neg] using alexanderCollisionQuotientRealTimeFlow_neg_apply positive (-t) q

end Boltzmann.HardSphere
