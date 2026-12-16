module

public import Boltzmann.HardSphere.AlexanderQuotientMeasure
public import Boltzmann.HardSphere.AlexanderOrdinaryFiniteWindowDomain

/-!
# Conullness for the actual quotient volume

The actual two-sided regular free witness is measurable in configuration
space. Its genuine quotient image is measurable because its full quotient
preimage is exactly its ordinary lift, using the already proved singleton
free fibers. Thus the real quotient sigma-algebra, not an assumed measurable
section, controls the image.

The actual ordinary inclusion is a measurable embedding. Mapping its comap
volume recovers ambient volume restricted to its actual image, which lies
in nonoverlap. Existing conullness of the two-sided regular witness passes
to this measure, and then to its genuine measurable quotient image. The
unchanged invariant quotient carrier and the literal two-sided finite-window
domains contain that witness and are therefore conull for the same measure.

No Borel measurability of the whole invariant carrier is assumed or inferred.
Conullness, category, full-domain openness and flow preservation remain
separate assertions. Dimension `2 <= d` is retained exactly where actual
global original existence is used to include the free witness in the core.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set MeasureTheory
open scoped NNReal

/-- The literal two-sided regular witness is Borel measurable, by the
actual sigma-compact exceptional carrier and its actual reversed preimage. -/
theorem measurableSet_alexanderTwoSidedRegularSet (d N : ℕ) (ε : ℝ) :
    MeasurableSet (alexanderTwoSidedRegularSet d N ε) := by
  have measurableSigma {S : Set (Boltzmann.Configuration d N)}
      (compact : IsSigmaCompact S) : MeasurableSet S := by
    obtain ⟨K, closed, covers⟩ := compact
    rw [← covers]
    exact MeasurableSet.iUnion (fun n => (closed n).isClosed.measurableSet)
  exact (Boltzmann.measurableSet_nonoverlapSet d N ε).diff
    ((measurableSigma (isSigmaCompact_alexanderDynamicalExceptionalSet d N ε)).union
      (measurableSigma (isSigmaCompact_reverse_preimage_alexanderDynamicalExceptionalSet d N ε)))

/-- The genuine image of a measurable strictly free set is measurable
in the canonical quotient sigma-algebra. Actual singleton free fibers
identify its full preimage; no chosen section is used. -/
theorem measurableSet_alexanderFreeQuotientImage
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {S : Set (Boltzmann.Configuration d N)}
    (free : S ⊆ originalZeroCollisionChronologyDomain d N ε 0)
    (measurableS : MeasurableSet S) :
    MeasurableSet (alexanderFreeQuotientImage hε S) := by
  change MeasurableSet (alexanderCollisionQuotientMk hε ⁻¹' alexanderFreeQuotientImage hε S)
  rw [preimage_alexanderFreeQuotientImage_of_subset_strictSeparation hε free]
  exact measurableS.preimage (measurableEmbedding_alexanderOrdinaryAmbient ε).measurable

/-- Almost every actual ordinary representative for its explicit volume
lies in the actual two-sided regular witness. This is transfer along the
proved inclusion embedding, not a change to the physical measure. -/
theorem ae_mem_alexanderTwoSidedRegularSet_ordinaryVolume
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ z : AlexanderOrdinaryConfiguration d N ε ∂alexanderOrdinaryVolume d N ε,
      z.1.1 ∈ alexanderTwoSidedRegularSet d N ε := by
  let inclusion := fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1
  have embedding : MeasurableEmbedding inclusion :=
    measurableEmbedding_alexanderOrdinaryAmbient ε
  have physical : range inclusion ⊆ Boltzmann.nonoverlapSet d N ε := by
    rintro Z ⟨z, rfl⟩
    exact z.1.property
  have restricted : ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (range inclusion),
      Z ∈ alexanderTwoSidedRegularSet d N ε :=
    ae_restrict_of_ae_restrict_of_subset physical (ae_mem_alexanderTwoSidedRegularSet hε)
  have mapped : ∀ᵐ Z : Boltzmann.Configuration d N
      ∂(alexanderOrdinaryVolume d N ε).map inclusion,
      Z ∈ alexanderTwoSidedRegularSet d N ε := by
    change ∀ᵐ Z : Boltzmann.Configuration d N ∂(volume.comap inclusion).map inclusion,
      Z ∈ alexanderTwoSidedRegularSet d N ε
    rw [embedding.map_comap]
    exact restricted
  exact embedding.ae_map_iff.mp mapped

/-- The actual ordinary volume has exactly the same total physical
nonoverlap volume under inclusion. The discarded singular states form a
null set by actual original existence, not by an assumed carrier equality. -/
theorem measurePreserving_alexanderOrdinaryAmbient
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    MeasurePreserving (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1)
      (alexanderOrdinaryVolume d N ε)
      (volume.restrict (Boltzmann.nonoverlapSet d N ε)) := by
  let inclusion := fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1
  have embedding : MeasurableEmbedding inclusion :=
    measurableEmbedding_alexanderOrdinaryAmbient ε
  have physical : range inclusion ⊆ Boltzmann.nonoverlapSet d N ε := by
    rintro Z ⟨z, rfl⟩
    exact z.1.property
  have full : ∀ᵐ Z : Boltzmann.Configuration d N
      ∂volume.restrict (Boltzmann.nonoverlapSet d N ε), Z ∈ range inclusion := by
    filter_upwards [ae_mem_alexanderOriginalInvariantCarrier (N := N) hd hε] with Z member
    exact ⟨(alexanderInvariantCoreIncomingConfiguration hε ⟨Z, member⟩).1, rfl⟩
  refine ⟨embedding.measurable, ?_⟩
  change (volume.comap inclusion).map inclusion = _
  rw [embedding.map_comap]
  calc
    volume.restrict (range inclusion) =
        (volume.restrict (Boltzmann.nonoverlapSet d N ε)).restrict (range inclusion) := by
      rw [Measure.restrict_restrict embedding.measurableSet_range,
        inter_eq_self_of_subset_left physical]
    _ = _ := Measure.restrict_eq_self_of_ae_mem full

/-- The genuine measurable free-witness image is conull for the actual
quotient volume. Collision-boundary classes stay in the full target carrier;
only the sufficient conull witness is chosen in the free locus. -/
theorem ae_mem_alexanderFreeQuotientImage_twoSidedRegularSet
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ q : AlexanderCollisionQuotient d N ε hε ∂alexanderCollisionQuotientVolume d N hε,
      q ∈ alexanderFreeQuotientImage hε (alexanderTwoSidedRegularSet d N ε) := by
  have free : alexanderTwoSidedRegularSet d N ε ⊆
      originalZeroCollisionChronologyDomain d N ε 0 := by
    intro Z member
    exact mem_originalZeroCollisionChronologyDomain_zero_iff.mpr
      (alexanderTwoSidedRegularSet_strictlySeparated member)
  have imageMeasurable := measurableSet_alexanderFreeQuotientImage hε free
    (measurableSet_alexanderTwoSidedRegularSet d N ε)
  apply (MeasureTheory.ae_map_iff
    (measurable_alexanderCollisionQuotientMk hε).aemeasurable imageMeasurable).mpr
  filter_upwards [ae_mem_alexanderTwoSidedRegularSet_ordinaryVolume (d := d) (N := N) hε]
    with z member
  exact ⟨z, member, rfl⟩

/-- The unchanged actual invariant quotient carrier is conull for the
actual quotient volume. This does not assert its raw Borel measurability,
and it does not derive residuality from a measure statement. -/
theorem ae_mem_alexanderOriginalInvariantQuotientCarrier
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᵐ q : AlexanderCollisionQuotient d N ε hε ∂alexanderCollisionQuotientVolume d N hε,
      q ∈ alexanderOriginalInvariantQuotientCarrier d N hε :=
  (ae_mem_alexanderFreeQuotientImage_twoSidedRegularSet hε).mono
    (fun _ member =>
      alexanderFreeQuotientImage_twoSidedRegularSet_subset_invariantQuotientCarrier hd hε member)

/-- Every literal two-sided finite-window existence domain is conull for
the same genuine quotient volume. Full-domain openness and the actual local
fixed-time measure-preserving diffeomorphisms are not supplied by this fact. -/
theorem ae_mem_alexanderOrdinaryFiniteWindowDomain
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    ∀ᵐ q : AlexanderCollisionQuotient d N ε hε ∂alexanderCollisionQuotientVolume d N hε,
      q ∈ alexanderOrdinaryFiniteWindowDomain d N hε T :=
  (ae_mem_alexanderOriginalInvariantQuotientCarrier hd hε).mono
    (fun _ member =>
      alexanderOriginalInvariantQuotientCarrier_subset_ordinaryFiniteWindowDomain hε T member)

end Boltzmann.HardSphere
