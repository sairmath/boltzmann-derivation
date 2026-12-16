module

public import Boltzmann.HardSphere.AlexanderIncomingScatteringProjection
public import Boltzmann.HardSphere.AlexanderOriginalRealTimeNullImages

/-!
# Exact Borel, volume-preserving raw flow on the closed-null complement

Restriction of the unchanged actual real-time flow gives genuine raw
equivalences with negative-time inverses. Measurability follows by commuting
with the genuine Borel embedding into the quotient, not by an AE alteration.
The existing AE ambient-volume identity then gives exact preservation of the
existing regular-subtype measure by injective inclusion and measure maps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set

/-- The unchanged raw real-time action on the SAME closed-null
complement, with its actual negative-time action as inverse. -/
def alexanderIncomingScatteringRealTimeEquiv
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) (t : ℝ) :
    Equiv.Perm (OriginalRegularConfiguration d N ε (alexanderIncomingScatteringExceptionalSet positive)) where
  toFun Z := ⟨alexanderOriginalRealTimeFlow positive t Z.1,
    alexanderIncomingScatteringRegularSet_mapsTo positive t Z.2⟩
  invFun Z := ⟨alexanderOriginalRealTimeFlow positive (-t) Z.1,
    alexanderIncomingScatteringRegularSet_mapsTo positive (-t) Z.2⟩
  left_inv Z := Subtype.ext (alexanderOriginalRealTimeFlow_inverse positive t Z.1)
  right_inv Z := by
    apply Subtype.ext
    simpa only [neg_neg] using alexanderOriginalRealTimeFlow_inverse positive (-t) Z.1

/-- The raw restricted equivalence has exactly the existing physical
representative as its underlying value. -/
theorem alexanderIncomingScatteringRealTimeEquiv_apply
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) (t : ℝ)
    (Z : OriginalRegularConfiguration d N ε (alexanderIncomingScatteringExceptionalSet positive)) :
    (alexanderIncomingScatteringRealTimeEquiv positive t Z).1 =
      alexanderOriginalRealTimeFlow positive t Z.1 := rfl

/-- Exact raw Borel measurability follows from the actual commuting
projection and its proved measurable-embedding property. -/
theorem measurable_alexanderIncomingScatteringRealTimeEquiv
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (t : ℝ) :
    Measurable (alexanderIncomingScatteringRealTimeEquiv (d := d) (N := N) positive t) := by
  have embedding := measurableEmbedding_alexanderIncomingScatteringRegularProjection
    (N := N) dimension positive
  apply embedding.measurable_comp_iff.mp
  have same : alexanderIncomingScatteringRegularProjection (d := d) (N := N) positive ∘
      alexanderIncomingScatteringRealTimeEquiv positive t =
      alexanderCollisionQuotientRealTimeFlow positive t ∘
        alexanderIncomingScatteringRegularProjection positive := by
    funext Z
    exact alexanderIncomingScatteringRegularProjection_flow positive t Z
  rw [same]
  exact (measurable_alexanderCollisionQuotientRealTimeFlow positive t).comp embedding.measurable

/-- A genuine raw measurable equivalence for the ORIGINAL subtype
Borel structure, not its completion or an AE-equal flow replacement. -/
def alexanderIncomingScatteringRealTimeMeasurableEquiv
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (t : ℝ) :
    OriginalRegularConfiguration d N ε (alexanderIncomingScatteringExceptionalSet positive) ≃ᵐ
      OriginalRegularConfiguration d N ε (alexanderIncomingScatteringExceptionalSet positive) where
  toEquiv := alexanderIncomingScatteringRealTimeEquiv positive t
  measurable_toFun := measurable_alexanderIncomingScatteringRealTimeEquiv dimension positive t
  measurable_invFun := measurable_alexanderIncomingScatteringRealTimeEquiv dimension positive (-t)

/-- Exact preservation of the EXISTING regular-subtype measure.
The ambient representative only needs its already proved AE measurability;
the restricted flow itself was separately proved genuinely Borel. -/
theorem measurePreserving_alexanderIncomingScatteringRealTimeEquiv
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (t : ℝ) :
    MeasurePreserving (alexanderIncomingScatteringRealTimeEquiv (d := d) (N := N) positive t)
      (originalRegularMeasure d N ε (alexanderIncomingScatteringExceptionalSet positive))
      (originalRegularMeasure d N ε (alexanderIncomingScatteringExceptionalSet positive)) := by
  have actionMeasurable := measurable_alexanderIncomingScatteringRealTimeEquiv (N := N) dimension positive t
  have inclusion := MeasurableEmbedding.subtype_coe (measurableSet_originalRegularSet (ε := ε)
    (isClosed_alexanderIncomingScatteringExceptionalSet (N := N) dimension positive))
  have inclusionMap := map_incomingScatteringRegularMeasure_subtypeVal (N := N) dimension positive
  obtain ⟨rawMeasurable, rawMap⟩ := aemeasurable_map_alexanderOriginalRealTimeFlow (N := N) dimension positive t
  have measured : AEMeasurable (alexanderOriginalRealTimeFlow positive t)
      (Measure.map Subtype.val
        (originalRegularMeasure d N ε (alexanderIncomingScatteringExceptionalSet positive))) := by
    rw [inclusionMap]
    exact rawMeasurable
  refine ⟨actionMeasurable, ?_⟩
  apply inclusion.map_injective
  rw [Measure.map_map measurable_subtype_coe actionMeasurable]
  change Measure.map (alexanderOriginalRealTimeFlow positive t ∘ Subtype.val)
      (originalRegularMeasure d N ε (alexanderIncomingScatteringExceptionalSet positive)) = _
  rw [← measured.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable, inclusionMap, rawMap]

/-- Exact zero-time identity on the full raw regular carrier. -/
theorem alexanderIncomingScatteringRealTimeMeasurableEquiv_zero
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε)
    (Z : OriginalRegularConfiguration d N ε (alexanderIncomingScatteringExceptionalSet positive)) :
    alexanderIncomingScatteringRealTimeMeasurableEquiv dimension positive 0 Z = Z :=
  Subtype.ext (alexanderOriginalRealTimeFlow_zero positive Z.1)

/-- The chronological real-time group law holds at every regular
phase: first `s`, then `t`, with no exceptional time exclusions. -/
theorem alexanderIncomingScatteringRealTimeMeasurableEquiv_add
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (s t : ℝ)
    (Z : OriginalRegularConfiguration d N ε (alexanderIncomingScatteringExceptionalSet positive)) :
    alexanderIncomingScatteringRealTimeMeasurableEquiv dimension positive (s + t) Z =
      alexanderIncomingScatteringRealTimeMeasurableEquiv dimension positive t
        (alexanderIncomingScatteringRealTimeMeasurableEquiv dimension positive s Z) :=
  Subtype.ext (alexanderOriginalRealTimeFlow_add positive s t Z.1)

end Boltzmann.HardSphere
