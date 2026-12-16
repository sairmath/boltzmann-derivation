module

public import Boltzmann.HardSphere.AlexanderScatteringQuotientRealization
public import Boltzmann.HardSphere.AlexanderQuotientConull

/-!
# Conullness and the closed null complement in the actual quotient

The physical lift's AE coverage transfers along the genuine ordinary
inclusion, whose exact volume preservation has already been proved.
Injectivity identifies any ordinary representative supplied by coverage
with the actual input representative. Pushforward then proves conullness
for the SAME canonical quotient volume. Together with actual openness,
this gives a closed null complement in the collision QUOTIENT.

The measure and topology are explicitly those of the quotient, not ambient
configuration space. No incoming-section continuity or globally
nonsimultaneous carrier is inferred. Thus this is not yet a constructor of
the raw-phase closed-null OriginalHardSphereRegularityInput.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set

/-- Openness in the genuine quotient yields Borel measurability for
its canonical sigma-algebra, with no chosen measurable section. -/
theorem measurableSet_alexanderScatteringQuotientDomain
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    MeasurableSet (alexanderScatteringQuotientDomain (N := N) dimension positive) := by
  letI : BorelSpace (AlexanderCollisionQuotient d N ε positive) :=
    borelSpace_alexanderCollisionQuotient positive
  exact (isOpen_alexanderScatteringQuotientDomain dimension positive).measurableSet

/-- Almost every ACTUAL ordinary representative projects into the
same open scattering domain. Actual inclusion injectivity, not arbitrary
section choice or cardinality, identifies the representative. -/
theorem ae_mem_scatteringQuotientDomain_ordinaryVolume
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    ∀ᵐ z : AlexanderOrdinaryConfiguration d N ε ∂alexanderOrdinaryVolume d N ε,
      alexanderCollisionQuotientMk positive z ∈ alexanderScatteringQuotientDomain dimension positive := by
  let inclusion := fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1
  have mapped : ∀ᵐ Z : Boltzmann.Configuration d N
      ∂(alexanderOrdinaryVolume d N ε).map inclusion,
      ∃ z : AlexanderOrdinaryConfiguration d N ε,
        z.1.1 = Z ∧ alexanderCollisionQuotientMk positive z ∈
          alexanderScatteringQuotientDomain dimension positive := by
    rw [(measurePreserving_alexanderOrdinaryAmbient (N := N) dimension positive).map_eq]
    exact scatteringQuotientDomain_lift_ae dimension positive
  have pulled := ae_of_ae_map
    (measurableEmbedding_alexanderOrdinaryAmbient (d := d) (N := N) ε).measurable.aemeasurable mapped
  filter_upwards [pulled] with z witness
  obtain ⟨w, equal, member⟩ := witness
  have same : w = z := (measurableEmbedding_alexanderOrdinaryAmbient ε).injective equal
  simpa only [same] using member

/-- The open scattering domain is conull for the canonical, uncompleted
quotient volume defined by the full ordinary representative pushforward. -/
theorem ae_mem_alexanderScatteringQuotientDomain
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    ∀ᵐ q : AlexanderCollisionQuotient d N ε positive
      ∂alexanderCollisionQuotientVolume d N positive,
      q ∈ alexanderScatteringQuotientDomain dimension positive := by
  apply (MeasureTheory.ae_map_iff
    (measurable_alexanderCollisionQuotientMk positive).aemeasurable
    (measurableSet_alexanderScatteringQuotientDomain dimension positive)).mpr
  exact ae_mem_scatteringQuotientDomain_ordinaryVolume dimension positive

/-- The SAME complement is both closed and null in the genuine
collision quotient. Neither ambient closedness nor exclusion of every
simultaneous event is silently substituted for this precise conclusion. -/
theorem closed_null_scatteringQuotientComplement
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    IsClosed (alexanderScatteringQuotientDomain (N := N) dimension positive)ᶜ ∧
      alexanderCollisionQuotientVolume d N positive
        (alexanderScatteringQuotientDomain dimension positive)ᶜ = 0 :=
  ⟨(isOpen_alexanderScatteringQuotientDomain dimension positive).isClosed_compl,
    ae_iff.mp (ae_mem_alexanderScatteringQuotientDomain dimension positive)⟩

end Boltzmann.HardSphere
