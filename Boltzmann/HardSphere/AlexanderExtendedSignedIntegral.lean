module

public import Boltzmann.HardSphere.AlexanderExtendedMeasuredPartition
public import Boltzmann.HardSphere.AlexanderExtendedNullImages
public import Boltzmann.HardSphere.AlexanderSignedPartitionIntegration

/-!
# The actual E signed all-preimage integral theorem

This is the E part of Alexander.tex (4). The SAME invariant E raw flow
used by the signed semigroup supplies every preimage, including its
stationary exceptional fallback. Its measurable branch partition, finite
fibers and null images are all proved from physical construction and BFK.
No branch, volume, finite-fiber or summability premise is added here.

This theorem does not assert the history-dependent truncated analogue,
source-exact cluster semantics or full closure of both supplied TeX files.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- For every integrable real function, the actual signed E all-preimage
operator is integrable and preserves its integral over FULL Euclidean
configuration space. Initial overlaps are retained, as are the exact
incoming endpoint convention, fixed nonnegative clock, dimension and
positive diameter. All physical branch and multiplicity facts are derived. -/
theorem integrable_integral_alexanderExtendedInvariantFlowOperatorReal
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ) (integrable : Integrable f volume) :
    Integrable ((alexanderExtendedInvariantRegularRealization hd hε).flowOperatorReal T f) volume ∧
      (∫ W, (alexanderExtendedInvariantRegularRealization hd hε).flowOperatorReal T f W ∂volume) =
        ∫ Z, f Z ∂volume := by
  letI := configurationVolume_isAddHaarMeasure d N
  obtain ⟨sources, measurable, disjoint, cover, branches⟩ :=
    exists_measurable_partition_alexanderExtendedInvariantFlow (N := N) hd hε T
  choose L derivative injective unitJacobian using branches
  exact integrable_integral_phaseFiberSumReal_of_countable_partition volume
    ((alexanderExtendedInvariantRegularRealization hd hε).flowMap T)
    (finite_fiber_alexanderExtendedInvariantFlow hd hε T)
    (fun {bad} null => volume_image_alexanderExtendedInvariantFlow_of_null hd hε T (bad := bad) null)
    sources measurable disjoint cover L derivative injective unitJacobian f integrable

end Boltzmann.HardSphere
