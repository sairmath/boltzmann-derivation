module

public import Boltzmann.HardSphere.AlexanderOriginalRealTimeVolume

/-!
# Null images of the exact ordinary real-time representative

The actual core group and its inverse preserve nonoverlap-restricted
volume. This gives null images on the physical carrier. Outside the
carrier the representative is stationary; no physical certificate is
asserted there. Combining these facts gives ambient null images for this
same pointwise representative, as required by signed fiber comparisons.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set

/-- The actual all-real-time representative has its exact inverse at
every ambient point, including the stationary uncertified complement. -/
theorem alexanderOriginalRealTimeFlow_inverse
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ) (Z : Boltzmann.Configuration d N) :
    alexanderOriginalRealTimeFlow hε (-t) (alexanderOriginalRealTimeFlow hε t Z) = Z := by
  rw [← alexanderOriginalRealTimeFlow_add, add_neg_cancel, alexanderOriginalRealTimeFlow_zero]

/-- The non-strict physical nonoverlap carrier is preserved pointwise,
including incoming collision states and stationary exceptional states. -/
theorem alexanderOriginalRealTimeFlow_mapsTo_nonoverlap
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    MapsTo (alexanderOriginalRealTimeFlow hε t)
      (Boltzmann.nonoverlapSet d N ε) (Boltzmann.nonoverlapSet d N ε) := by
  intro Z physical
  by_cases member : Z ∈ alexanderOriginalInvariantCarrier d N ε
  · simp only [alexanderOriginalRealTimeFlow, dite_eq_left member]
    exact originalDynamicsExistsDomain_subset_nonoverlap
      (alexanderOriginalInvariantCarrier_subset_existsDomain
        (alexanderOriginalRealTimeEquiv hε t ⟨Z, member⟩).property)
  · simpa only [alexanderOriginalRealTimeFlow, dite_eq_right member] using physical

/-- The exact original raw flow sends every ambient null source to a
null image. The proof uses the actual inverse and restricted physical
volume, with a separate stationary treatment outside nonoverlap. -/
theorem volume_image_alexanderOriginalRealTimeFlow_of_null
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ)
    {bad : Set (Boltzmann.Configuration d N)} (badNull : volume bad = 0) :
    volume (alexanderOriginalRealTimeFlow hε t '' bad) = 0 := by
  let D := Boltzmann.nonoverlapSet d N ε
  let μ : Measure (Boltzmann.Configuration d N) := volume.restrict D
  have restrictedNull : μ bad = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.le_iff'.mp Measure.restrict_le_self bad).trans_eq badNull)
  obtain ⟨measurable, preserves⟩ := aemeasurable_map_alexanderOriginalRealTimeFlow (N := N) hd hε (-t)
  have inverseNull : μ (alexanderOriginalRealTimeFlow hε (-t) ⁻¹' bad) = 0 :=
    Measure.preimage_null_of_map_null measurable (by rw [preserves]; exact restrictedNull)
  have ambientNull : volume ((alexanderOriginalRealTimeFlow hε (-t) ⁻¹' bad) ∩ D) = 0 := by
    rwa [show μ = volume.restrict D from rfl,
      Measure.restrict_apply' (Boltzmann.measurableSet_nonoverlapSet d N ε)] at inverseNull
  apply measure_mono_null (t := bad ∪ ((alexanderOriginalRealTimeFlow hε (-t) ⁻¹' bad) ∩ D)) ?_
    (measure_union_null badNull ambientNull)
  rintro W ⟨Z, member, rfl⟩
  by_cases physical : Z ∈ D
  · exact Or.inr ⟨by simpa only [mem_preimage, alexanderOriginalRealTimeFlow_inverse] using member,
      alexanderOriginalRealTimeFlow_mapsTo_nonoverlap hε t physical⟩
  · have outside : Z ∉ alexanderOriginalInvariantCarrier d N ε :=
      fun core => physical (originalDynamicsExistsDomain_subset_nonoverlap
        (alexanderOriginalInvariantCarrier_subset_existsDomain core))
    exact Or.inl (by simpa only [alexanderOriginalRealTimeFlow, dite_eq_right outside] using member)

end Boltzmann.HardSphere
