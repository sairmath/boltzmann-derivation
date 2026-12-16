module

public import Boltzmann.HardSphere.AlexanderForwardRawWord
public import Boltzmann.HardSphere.AlexanderSignedTransfer
public import Boltzmann.HardSphere.AlexanderOriginalZeroChart

/-!
# Null images for the SAME invariant E-flow representative

All certified E trajectories, not only the computational conull family,
admit a countable smooth raw forward-word representation. Consequently
every null initial set has null image under the invariant raw E map. This
includes physically certified inputs in the larger construction exceptional
set and actual time-zero collisions. Its genuinely uncertified complement
uses the stationary fallback, whose image is again null.

No equality of fibers is inferred from AE equality of raw maps. The signed
input-AE congruence below uses null images of this exact representative.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- Each actual smooth raw forward word sends null subsets of its
analytic source to null sets, including source states at zero-root events. -/
theorem volume_forwardRawWord_image_inter_of_null
    {d N : ℕ} (ε : ℝ) (word : List (AlexanderBackwardPair N))
    {bad : Set (Boltzmann.Configuration d N)} (bad_null : volume bad = 0) :
    volume (alexanderForwardRawWordOrigin ε word ''
      (alexanderForwardRawWordDomain ε word ∩ bad)) = 0 := by
  letI := configurationVolume_isAddHaarMeasure d N
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((differentiableOn_alexanderForwardRawWordOrigin ε word).mono inter_subset_left)
    (measure_mono_null inter_subset_right bad_null)

/-- Every fixed-time invariant raw E-flow sends every null set to a
null set. Both its full physical domain and its stationary exceptional
complement are handled for this SAME pointwise representative. -/
theorem volume_image_alexanderExtendedInvariantFlow_of_null
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0)
    {bad : Set (Boltzmann.Configuration d N)} (bad_null : volume bad = 0) :
    volume ((alexanderExtendedInvariantRegularRealization hd hε).flowMap T '' bad) = 0 := by
  letI := configurationVolume_isAddHaarMeasure d N
  let realization := alexanderExtendedInvariantRegularRealization (N := N) hd hε
  let images := fun word : List (AlexanderBackwardPair N) =>
    configurationFreeTransport (T : ℝ) '' (alexanderForwardRawWordOrigin ε word ''
      (alexanderForwardRawWordDomain ε word ∩ bad))
  have nullWord (word : List (AlexanderBackwardPair N)) : volume (images word) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (f := configurationFreeTransport (T : ℝ))
    · intro Z _
      exact (hasFDerivAt_configurationFreeTransport (T : ℝ) Z).differentiableAt.differentiableWithinAt
    · exact volume_forwardRawWord_image_inter_of_null ε word bad_null
  apply measure_mono_null (t := bad ∪ ⋃ word, images word) ?_
    (measure_union_null bad_null (measure_iUnion_null nullWord))
  rintro _ ⟨Z, badZ, rfl⟩
  by_cases exceptional : Z ∈ realization.exceptional
  · apply Or.inl
    change realization.flowMap T Z ∈ bad
    simpa only [ModifiedDynamicsRegularRealization.flowMap,
      ModifiedDynamicsRegularRealization.trajectory,
      ModifiedDynamicsRegularRealization.extendTrajectory, dite_eq_left exceptional] using badZ
  · apply Or.inr
    let certificate : ExtendedDynamicsCertificate ε Z := realization.certificate Z exceptional
    obtain ⟨word, domain, value⟩ := certificate.exists_forwardRawWord T
    have actual : realization.flowMap T Z = certificate.trajectory T := by
      change realization.extendTrajectory (fun initial _ => initial) Z T = _
      rw [realization.extendTrajectory_eq_certificate _ exceptional]
    apply Set.mem_iUnion.mpr
    refine ⟨word, alexanderForwardRawWordOrigin ε word Z,
      ⟨Z, ⟨domain, badZ⟩, rfl⟩, ?_⟩
    exact value.symm.trans actual.symm

/-- Signed all-preimage sums for the invariant E representative respect
input AE equality, because actual null-image preservation is now proved
for that very same map, not merely for an AE-equal construction. -/
theorem alexanderExtendedInvariantFlowOperatorReal_ae_congr
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0)
    {f g : Boltzmann.Configuration d N → ℝ} (same : f =ᵐ[volume] g) :
    (alexanderExtendedInvariantRegularRealization hd hε).flowOperatorReal T f =ᵐ[volume]
      (alexanderExtendedInvariantRegularRealization hd hε).flowOperatorReal T g := by
  have bad_null : volume {Z | f Z ≠ g Z} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [same] with Z equality
    exact not_not_intro equality
  have image_null := volume_image_alexanderExtendedInvariantFlow_of_null hd hε T bad_null
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp image_null] with W outside
  apply tsum_congr
  intro Z
  by_contra different
  exact outside ⟨Z.1, different, Z.2⟩

end Boltzmann.HardSphere
