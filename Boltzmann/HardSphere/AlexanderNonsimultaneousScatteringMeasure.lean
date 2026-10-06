module

public import Boltzmann.HardSphere.AlexanderNonsimultaneousScatteringDomain

/-!
# The same open nonsimultaneous carrier is conull in the actual quotient

The proved actual AE original laws, global nonsimultaneity and geometric
tail coverage feed the constructive chronology recognition theorem. Thus
almost every physical phase lifts into the SAME open word-defined carrier.
Genuine ordinary inclusion and quotient pushforward then transfer conullness
to the canonical uncompleted quotient volume.

The displayed complement is closed and null in the COLLISION QUOTIENT.
Incoming raw-phase topology and the exact OriginalHardSphereRegularityInput
are not inferred from this quotient result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set

/-- The genuine open word-defined carrier is measurable for the
unchanged quotient Borel structure. -/
theorem measurableSet_alexanderNonsimultaneousScatteringQuotientDomain
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    MeasurableSet (alexanderNonsimultaneousScatteringQuotientDomain (d := d) (N := N) positive) := by
  letI : BorelSpace (AlexanderCollisionQuotient d N ε positive) :=
    borelSpace_alexanderCollisionQuotient positive
  exact (isOpen_alexanderNonsimultaneousScatteringQuotientDomain dimension positive).measurableSet

/-- Actual AE physical laws, actual global unordered nonsimultaneity
and actual geometric tails yield conull coverage by this SAME constructed
open carrier. No regularity or realization certificate is an input. -/
theorem nonsimultaneousScatteringDomain_lift_ae
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      ∃ z : AlexanderOrdinaryConfiguration d N ε,
        z.1.1 = Z ∧ alexanderCollisionQuotientMk positive z ∈
          alexanderNonsimultaneousScatteringQuotientDomain positive := by
  filter_upwards [alexanderOriginalRealTimeFlow_original_ae (N := N) dimension positive,
    alexanderOriginalRealTimeFlow_noSimultaneousCollisions_ae (N := N) dimension positive,
    alexanderOriginalRealTimeFlow_scatteringTails_ae (N := N) dimension positive]
    with Z original unique tails
  obtain ⟨n, nonzero, _events, future, past⟩ := tails
  let z := original.alexanderOrdinaryConfigurationAt positive 0
  refine ⟨z, alexanderOriginalRealTimeFlow_zero positive Z, ?_⟩
  exact mem_nonsimultaneousScatteringDomain_of_realTimeOriginal positive original unique z rfl
    n nonzero future past

/-- The literal ordinary representatives have conull membership after
the actual quotient projection. Inclusion injectivity identifies the AE
witness with the original input phase, not with a guessed section. -/
theorem ae_mem_nonsimultaneousScatteringDomain_ordinaryVolume
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    ∀ᵐ z : AlexanderOrdinaryConfiguration d N ε ∂alexanderOrdinaryVolume d N ε,
      alexanderCollisionQuotientMk positive z ∈
        alexanderNonsimultaneousScatteringQuotientDomain positive := by
  let inclusion := fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1
  have mapped : ∀ᵐ Z : Boltzmann.Configuration d N
      ∂(alexanderOrdinaryVolume d N ε).map inclusion,
      ∃ z : AlexanderOrdinaryConfiguration d N ε,
        z.1.1 = Z ∧ alexanderCollisionQuotientMk positive z ∈
          alexanderNonsimultaneousScatteringQuotientDomain positive := by
    rw [(measurePreserving_alexanderOrdinaryAmbient (N := N) dimension positive).map_eq]
    exact nonsimultaneousScatteringDomain_lift_ae dimension positive
  have pulled := ae_of_ae_map
    (measurableEmbedding_alexanderOrdinaryAmbient (d := d) (N := N) ε).measurable.aemeasurable mapped
  filter_upwards [pulled] with z witness
  obtain ⟨w, equal, member⟩ := witness
  have same : w = z := (measurableEmbedding_alexanderOrdinaryAmbient ε).injective equal
  simpa only [same] using member

/-- Conullness for the SAME canonical uncompleted quotient volume.
Actual nonsimultaneous trajectories and carrier openness were constructed
before this measure transport, not postulated as a new input. -/
theorem ae_mem_alexanderNonsimultaneousScatteringQuotientDomain
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    ∀ᵐ q : AlexanderCollisionQuotient d N ε positive
      ∂alexanderCollisionQuotientVolume d N positive,
      q ∈ alexanderNonsimultaneousScatteringQuotientDomain positive := by
  apply (MeasureTheory.ae_map_iff
    (measurable_alexanderCollisionQuotientMk positive).aemeasurable
    (measurableSet_alexanderNonsimultaneousScatteringQuotientDomain dimension positive)).mpr
  exact ae_mem_nonsimultaneousScatteringDomain_ordinaryVolume dimension positive

/-- The constructed open invariant nonsimultaneous carrier has a
closed null complement in the genuine QUOTIENT topology and measure.
This is not raw incoming-phase closedness or the final consumer certificate. -/
theorem closed_null_nonsimultaneousScatteringQuotientComplement
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    IsClosed (alexanderNonsimultaneousScatteringQuotientDomain (d := d) (N := N) positive)ᶜ ∧
      alexanderCollisionQuotientVolume d N positive
        (alexanderNonsimultaneousScatteringQuotientDomain positive)ᶜ = 0 :=
  ⟨(isOpen_alexanderNonsimultaneousScatteringQuotientDomain dimension positive).isClosed_compl,
    ae_iff.mp (ae_mem_alexanderNonsimultaneousScatteringQuotientDomain dimension positive)⟩

end Boltzmann.HardSphere
