module

public import Boltzmann.HardSphere.AlexanderGlobalConstruction
public import Boltzmann.HardSphere.AlexanderModifiedUniqueness
public import Boltzmann.HardSphere.AlexanderRegularRealization

/-!
# Alexander well-definedness from actual hard-sphere trajectories

The finite-history construction and the independent comparison uniqueness
proof close the actual Definition 3.15 almost-everywhere statement. The
single exceptional set is explicitly constructed from the geometric bad
set and genuine rational one-collision branches. Neither existence nor
uniqueness is supplied as a replacement premise.

The Definition 4.3 corollary retains the existing truncation context and
its history-reduction oracle. It proves dynamics for that exact supplied
gate; it does not construct or validate the independent molecule-reduction
oracle. This module proves Proposition 4.5(1), not all of Proposition 4.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

/-- Actual existence and uniqueness outside the explicit single null set,
for the exact history-dependent governing rule and source conventions. -/
theorem modifiedDynamicsWellDefinedAt_of_notMem_dynamicalExceptionalSet
    {d N : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (hepsilon : 0 < epsilon)
    (Pro : ModifiedGoverningProperty d N epsilon) (Z : Boltzmann.Configuration d N)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N epsilon) :
    ModifiedDynamicsWellDefinedAt epsilon Pro Z := by
  obtain ⟨certificate, nongrazing, _⟩ :=
    exists_modifiedDynamicsCertificate_of_notMem_dynamicalExceptionalSet hd hepsilon Pro Z regular
  exact certificate.wellDefinedAt_of_nongrazing (fun t _ => nongrazing t)

/-- The exact almost-everywhere modified-dynamics target follows from
constructed trajectories, constructed nullity, and proved uniqueness. -/
theorem modifiedDynamicsWellDefinedAE_of_dimension_diameter
    {d N : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (hepsilon : 0 < epsilon)
    (Pro : ModifiedGoverningProperty d N epsilon) :
    ModifiedDynamicsWellDefinedAE epsilon Pro := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (volume_alexanderDynamicalExceptionalSet (d := d) (N := N) hepsilon)] with Z hZ
  exact modifiedDynamicsWellDefinedAt_of_notMem_dynamicalExceptionalSet hd hepsilon Pro Z hZ

/-- Every source certificate at a good initial state has the actual proved
BFK bound, by comparison with the constructed finite physical trajectory.
No finite-horizon regularity premise is imposed on this certificate. -/
theorem ModifiedDynamicsCertificate.satisfiesBFKCollisionBound_of_notMem_exceptional
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    {Z : Boltzmann.Configuration d N} (certificate : ModifiedDynamicsCertificate epsilon Pro Z)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N epsilon) :
    SatisfiesBFKCollisionBound epsilon certificate.trajectory := by
  obtain ⟨constructed, nongrazing, bound⟩ :=
    exists_modifiedDynamicsCertificate_of_notMem_dynamicalExceptionalSet
      certificate.dimension_at_least_two certificate.diameter_positive Pro Z regular
  have he := constructed.trajectory_eq_of_nongrazing certificate (fun t _ => nongrazing t)
  rw [← he]
  exact bound

/-- Finite-horizon regularity is now a consequence of the actual
construction and uniqueness, rather than an external Alexander premise. -/
theorem ModifiedDynamicsCertificate.regularTrajectoryOn_of_notMem_exceptional
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    {Z : Boltzmann.Configuration d N} (certificate : ModifiedDynamicsCertificate epsilon Pro Z)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N epsilon) (T : ℝ≥0) :
    RegularTrajectoryOn epsilon certificate.trajectory T :=
  certificate.satisfiesBFKCollisionBound_of_notMem_exceptional regular |>.regularTrajectoryOn T

/-- An actual regular-domain realization, with certificates only where
the source guarantees them. The exceptional set is independent of `Pro`.
This does not fabricate certificates at stationary grazing states. -/
def alexanderModifiedDynamicsRegularRealization
    {d N : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (hepsilon : 0 < epsilon)
    (Pro : ModifiedGoverningProperty d N epsilon) :
    ModifiedDynamicsRegularRealization epsilon Pro where
  exceptional := alexanderDynamicalExceptionalSet d N epsilon
  exceptional_null := volume_alexanderDynamicalExceptionalSet hepsilon
  certificate Z hZ := Classical.choose
    (modifiedDynamicsWellDefinedAt_of_notMem_dynamicalExceptionalSet hd hepsilon Pro Z hZ)
  trajectory_unique Z hZ := Classical.choose_spec
    (modifiedDynamicsWellDefinedAt_of_notMem_dynamicalExceptionalSet hd hepsilon Pro Z hZ)

/-- The selected regular realization satisfies the numerical BFK bound
almost everywhere as an actual total raw representative. No claim is made
that its arbitrary exceptional fallback obeys the governing rule. -/
theorem ae_alexanderModifiedDynamicsRegularRealization_collisionBound
    {d N : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (hepsilon : 0 < epsilon)
    (Pro : ModifiedGoverningProperty d N epsilon) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
      SatisfiesBFKCollisionBound epsilon
        ((alexanderModifiedDynamicsRegularRealization hd hepsilon Pro).trajectory Z) := by
  let realization := alexanderModifiedDynamicsRegularRealization hd hepsilon Pro
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null] with Z hZ
  change SatisfiesBFKCollisionBound epsilon (realization.trajectory Z)
  rw [ModifiedDynamicsRegularRealization.trajectory,
    realization.extendTrajectory_eq_certificate _ hZ]
  exact (realization.certificate Z hZ).satisfiesBFKCollisionBound_of_notMem_exceptional hZ

/-- Proposition 4.5(1) for E-dynamics on ambient Euclidean phase space,
including initial overlap and the source's non-strict contact convention. -/
theorem extendedDynamicsWellDefinedAE_of_dimension_diameter
    {d N : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (hepsilon : 0 < epsilon) :
    ExtendedDynamicsWellDefinedAE d N epsilon :=
  modifiedDynamicsWellDefinedAE_of_dimension_diameter hd hepsilon
    (extendedGoverningProperty d N epsilon)

/-- Actual well-definedness for each existing Definition 4.3 gate. Both
cluster-size readings and the supplied history-reduction context remain
explicit; no equality of those readings or oracle soundness is inferred. -/
theorem definition43TruncatedDynamicsWellDefinedAE_of_context
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (reading : Definition43ClusterSizeReading)
    (context : Definition43TruncationContext d N epsilon tau Lambda Gamma) :
    Definition43TruncatedDynamicsWellDefinedAE reading context :=
  modifiedDynamicsWellDefinedAE_of_dimension_diameter context.dimension_at_least_two
    context.epsilon_pos (definition43GoverningProperty reading context)

/-- The actual Proposition 4.5(1) conjunction, retaining all independent
Definition 4.3 context obligations. No total-certified realization is used. -/
theorem proposition45Part1Claim_of_context
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (reading : Definition43ClusterSizeReading)
    (context : Definition43TruncationContext d N epsilon tau Lambda Gamma) :
    Proposition45Part1Claim reading context :=
  ⟨extendedDynamicsWellDefinedAE_of_dimension_diameter context.dimension_at_least_two
      context.epsilon_pos,
    definition43TruncatedDynamicsWellDefinedAE_of_context reading context⟩

end Boltzmann.HardSphere
