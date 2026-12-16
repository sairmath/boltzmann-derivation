module

public import Boltzmann.HardSphere.AlexanderQuotientCountability
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Canonical measurable structure and volume on the actual collision quotient

The measurable structure is the pushforward sigma-algebra of the actual
ordinary representative space under the existing collision projection.
Its equality with the Borel sigma-algebra of the existing quotient topology
is proved using the Polish representative space and the already derived
T1 and second-countability properties. No arbitrary measurable equivalence
with the discontinuous incoming section is used.

The representative measure is explicitly the pullback of the existing
configuration Lebesgue volume along the actual ordinary inclusion. Its
pushforward defines the literal quotient volume. The inclusion is a proved
measurable embedding, and the quotient measure's evaluation on measurable
sets is exactly the ambient volume of their full ordinary representatives.

This module does not assert invariant-carrier conullness, completed-measure
preservation or local flow-volume preservation. Those further facts must
be proved for this actual measure, not assumed as a packaging certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set MeasureTheory

/-- The canonical quotient sigma-algebra of the actual ordinary
configuration carrier and the existing physical collision projection. -/
instance instMeasurableSpaceAlexanderCollisionQuotient
    (d N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    MeasurableSpace (AlexanderCollisionQuotient d N ε hε) :=
  MeasurableSpace.map (alexanderCollisionQuotientMk hε) inferInstance

/-- The genuine ordinary collision projection is measurable for its
canonical quotient sigma-algebra, with no regularity of a section assumed. -/
theorem measurable_alexanderCollisionQuotientMk
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Measurable (alexanderCollisionQuotientMk (d := d) (N := N) hε) := by
  intro S measurableS
  exact measurableS

/-- The actual ordinary nonoverlap carrier is Polish: it is an open
subset of the closed nonoverlap subset of finite Euclidean space. -/
theorem polishSpace_alexanderOrdinaryConfiguration
    {d N : ℕ} (ε : ℝ) :
    PolishSpace (AlexanderOrdinaryConfiguration d N ε) := by
  letI : PolishSpace (NonoverlapConfiguration d N ε) :=
    (Boltzmann.isClosed_nonoverlapSet d N ε).polishSpace
  exact (isOpen_setOf_alexanderOrdinaryNonoverlap (d := d) (N := N) ε).polishSpace

/-- The canonical quotient sigma-algebra is exactly the Borel structure
of the unchanged quotient topology. The source Polish property, target
separation and target countability are derived, not caller hypotheses. -/
theorem borelSpace_alexanderCollisionQuotient
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    BorelSpace (AlexanderCollisionQuotient d N ε hε) := by
  letI : PolishSpace (AlexanderOrdinaryConfiguration d N ε) :=
    polishSpace_alexanderOrdinaryConfiguration ε
  letI : T1Space (AlexanderCollisionQuotient d N ε hε) :=
    t1Space_alexanderCollisionQuotient hε
  letI : SecondCountableTopology (AlexanderCollisionQuotient d N ε hε) :=
    secondCountableTopology_alexanderCollisionQuotient hε
  exact ⟨(continuous_alexanderCollisionQuotientMk hε).map_eq_borel
    (isQuotientMap_alexanderCollisionQuotientMk hε).surjective⟩

/-- The literal double-subtype ordinary inclusion is a measurable
embedding. Its image measurability follows from the actual closed physical
carrier and the actual measurable ordinary locus, not an assumed section. -/
theorem measurableEmbedding_alexanderOrdinaryAmbient
    {d N : ℕ} (ε : ℝ) :
    MeasurableEmbedding (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1) := by
  have physical : MeasurableEmbedding
      (Subtype.val : NonoverlapConfiguration d N ε → Boltzmann.Configuration d N) :=
    MeasurableEmbedding.subtype_coe (Boltzmann.measurableSet_nonoverlapSet d N ε)
  have ordinary : MeasurableEmbedding
      (Subtype.val : AlexanderOrdinaryConfiguration d N ε → NonoverlapConfiguration d N ε) :=
    MeasurableEmbedding.subtype_coe
      ((measurableSet_setOf_alexanderOrdinaryCollisionState (d := d) (N := N) ε).preimage
        measurable_subtype_coe)
  exact physical.comp ordinary

/-- Literal configuration Lebesgue volume pulled back along the actual
ordinary inclusion. This retains the physical nonoverlap carrier and the
ordinary boundary representatives instead of choosing a free slice. -/
def alexanderOrdinaryVolume (d N : ℕ) (ε : ℝ) :
    Measure (AlexanderOrdinaryConfiguration d N ε) :=
  (volume : Measure (Boltzmann.Configuration d N)).comap
    (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1)

/-- Representative volume is exactly ambient Lebesgue volume of the
actual included configurations, even for a nonmeasurable test set. The
measurable embedding justifies the comap; it cannot silently be zero. -/
theorem alexanderOrdinaryVolume_apply
    {d N : ℕ} (ε : ℝ) (S : Set (AlexanderOrdinaryConfiguration d N ε)) :
    alexanderOrdinaryVolume d N ε S =
      volume ((fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1) '' S) := by
  change (Measure.comap (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1)
    (volume : Measure (Boltzmann.Configuration d N))) S = _
  exact (measurableEmbedding_alexanderOrdinaryAmbient ε).comap_apply
    (volume : Measure (Boltzmann.Configuration d N)) S

/-- The actual quotient volume is the pushforward of the literal
ordinary Lebesgue volume by the genuine collision projection. -/
def alexanderCollisionQuotientVolume
    (d N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Measure (AlexanderCollisionQuotient d N ε hε) :=
  (alexanderOrdinaryVolume d N ε).map (alexanderCollisionQuotientMk hε)

/-- On every measurable quotient set the actual quotient volume equals
the ambient volume of all its ordinary representatives. The full quotient
preimage, not a chosen incoming or free section, is the explicit carrier. -/
theorem alexanderCollisionQuotientVolume_apply
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (S : Set (AlexanderCollisionQuotient d N ε hε)) (measurableS : MeasurableSet S) :
    alexanderCollisionQuotientVolume d N hε S =
      volume ((fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1) ''
        (alexanderCollisionQuotientMk hε ⁻¹' S)) := by
  rw [alexanderCollisionQuotientVolume,
    Measure.map_apply (measurable_alexanderCollisionQuotientMk hε) measurableS,
    alexanderOrdinaryVolume_apply]

end Boltzmann.HardSphere
