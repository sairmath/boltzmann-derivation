module

public import Boltzmann.HardSphere.AlexanderScatteringQuotientInvariant
public import Boltzmann.HardSphere.AlexanderScatteringQuotientMeasure
public import Boltzmann.HardSphere.AlexanderQuotientBorelFlow

/-!
# The physical measure-preserving group on the same open scattering domain

The actual real-time quotient action restricts to the previously constructed
open conull scattering domain. Its inverse, continuity and volume law are
proved for this SAME domain, not borrowed from a larger invariant carrier
without verifying invariance. The measure is the literal pullback of the
canonical uncompleted quotient volume by the subtype inclusion.

These are quotient results. No nonsimultaneity of all points or closed
exceptional set in the incoming raw phase space is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set

/-- The actual action restricts to a genuine equivalence of the SAME
scattering domain, with its physical negative-time action as inverse. -/
def alexanderScatteringQuotientRealTimeEquiv
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (t : ℝ) :
    Equiv.Perm (alexanderScatteringQuotientDomain (N := N) dimension positive) where
  toFun q := ⟨alexanderCollisionQuotientRealTimeFlow positive t q.1,
    alexanderScatteringQuotientDomain_mapsTo dimension positive t q.property⟩
  invFun q := ⟨alexanderCollisionQuotientRealTimeFlow positive (-t) q.1,
    alexanderScatteringQuotientDomain_mapsTo dimension positive (-t) q.property⟩
  left_inv q := Subtype.ext (alexanderCollisionQuotientRealTimeFlow_neg_apply positive t q.1)
  right_inv q := by
    apply Subtype.ext
    simpa only [neg_neg] using alexanderCollisionQuotientRealTimeFlow_neg_apply positive (-t) q.1

/-- Restriction does not replace the actual quotient trajectory. -/
theorem alexanderScatteringQuotientRealTimeEquiv_apply
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (t : ℝ)
    (q : alexanderScatteringQuotientDomain (N := N) dimension positive) :
    (alexanderScatteringQuotientRealTimeEquiv dimension positive t q).1 =
      alexanderCollisionQuotientRealTimeFlow positive t q.1 := rfl

/-- Zero time is the exact identity on every scattering point. -/
theorem alexanderScatteringQuotientRealTimeEquiv_zero
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    alexanderScatteringQuotientRealTimeEquiv (N := N) dimension positive 0 = Equiv.refl _ := by
  ext q
  exact alexanderCollisionQuotientRealTimeFlow_zero positive q.1

/-- The real-time group law retains the physical order: first `s`,
then `t`, on the same scattering carrier throughout. -/
theorem alexanderScatteringQuotientRealTimeEquiv_add
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (s t : ℝ) :
    alexanderScatteringQuotientRealTimeEquiv (N := N) dimension positive (s + t) =
      (alexanderScatteringQuotientRealTimeEquiv dimension positive s).trans
        (alexanderScatteringQuotientRealTimeEquiv dimension positive t) := by
  ext q
  exact alexanderCollisionQuotientRealTimeFlow_add positive s t q.1

/-- Negative time is the inverse of the restricted equivalence. -/
theorem alexanderScatteringQuotientRealTimeEquiv_neg
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (t : ℝ) :
    alexanderScatteringQuotientRealTimeEquiv (N := N) dimension positive (-t) =
      (alexanderScatteringQuotientRealTimeEquiv dimension positive t).symm := by
  ext q
  rfl

/-- Each real-time slice is continuous for the genuine subspace
topology of this open scattering domain. -/
theorem continuous_alexanderScatteringQuotientRealTimeEquiv
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (t : ℝ) :
    Continuous (alexanderScatteringQuotientRealTimeEquiv (N := N) dimension positive t) := by
  apply Continuous.subtype_mk
  exact ((continuousOn_alexanderCollisionQuotientRealTimeFlow positive t).mono
    (alexanderScatteringQuotientDomain_subset_invariantCarrier dimension positive)).domRestrict

/-- The unchanged physical restriction is a homeomorphism of the
same open conull scattering carrier. -/
def alexanderScatteringQuotientRealTimeHomeomorph
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (t : ℝ) :
    alexanderScatteringQuotientDomain (N := N) dimension positive ≃ₜ
      alexanderScatteringQuotientDomain (N := N) dimension positive where
  toEquiv := alexanderScatteringQuotientRealTimeEquiv dimension positive t
  continuous_toFun := continuous_alexanderScatteringQuotientRealTimeEquiv dimension positive t
  continuous_invFun := continuous_alexanderScatteringQuotientRealTimeEquiv dimension positive (-t)

/-- The SAME restricted physical action is a measurable equivalence
for the inherited, uncompleted quotient sigma-algebra. -/
def alexanderScatteringQuotientRealTimeMeasurableEquiv
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (t : ℝ) :
    alexanderScatteringQuotientDomain (N := N) dimension positive ≃ᵐ
      alexanderScatteringQuotientDomain (N := N) dimension positive := by
  letI : BorelSpace (AlexanderCollisionQuotient d N ε positive) :=
    borelSpace_alexanderCollisionQuotient positive
  exact (alexanderScatteringQuotientRealTimeHomeomorph dimension positive t).toMeasurableEquiv

/-- The actual restricted group preserves the precise subtype volume.
This is derived by invariant restriction and injective measure transport,
not supplied as an extra dynamical hypothesis. -/
theorem measurePreserving_alexanderScatteringQuotientRealTimeEquiv
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (t : ℝ) :
    MeasurePreserving (alexanderScatteringQuotientRealTimeEquiv (N := N) dimension positive t)
      ((alexanderCollisionQuotientVolume d N positive).comap Subtype.val)
      ((alexanderCollisionQuotientVolume d N positive).comap Subtype.val) := by
  letI : BorelSpace (AlexanderCollisionQuotient d N ε positive) :=
    borelSpace_alexanderCollisionQuotient positive
  have setMeasurable := measurableSet_alexanderScatteringQuotientDomain (N := N) dimension positive
  have actionMeasurable :=
    (continuous_alexanderScatteringQuotientRealTimeEquiv (N := N) dimension positive t).measurable
  have inclusionPreserving := measurePreserving_subtype_coe
    (μa := alexanderCollisionQuotientVolume d N positive) setMeasurable
  have restricted := (measurePreserving_alexanderCollisionQuotientRealTimeFlow
    (N := N) dimension positive t).restrict_preimage setMeasurable
  rw [preimage_scatteringQuotientDomain_flow dimension positive t] at restricted
  refine ⟨actionMeasurable, ?_⟩
  apply (MeasurableEmbedding.subtype_coe setMeasurable).map_injective
  rw [Measure.map_map measurable_subtype_coe actionMeasurable]
  exact (restricted.comp inclusionPreserving).map_eq.trans inclusionPreserving.map_eq.symm

end Boltzmann.HardSphere
