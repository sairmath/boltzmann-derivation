module

public import Boltzmann.HardSphere.ExtendedOriginalAgreementAE

/-!
# Actual E pushforward of the original non-overlap volume

Locked source: arXiv:2408.07818v3, Definition 1.1, Proposition 1.2,
the exceptional-set convention on printed page 5, Remark 4.2,
Proposition 4.5(2), and its COMPLETE Appendix A proof, printed pages
3--5, 35 and 186--188.

The supplied original flow is a genuine measurable equivalence on its
literal regular subtype. Its measure is the pullback of ambient volume;
subtype inclusion pushes that measure to volume restricted to the ORIGINAL
closed non-overlap domain after removing only the supplied null set.

Extend the original flow by identity outside its own regular subtype.
This measurable representative preserves the restricted volume exactly.
The proved E/O agreement identifies EVERY raw E fallback with that same
representative almost everywhere for the restricted measure. Thus both
AE measurability and the exact pushforward law are derived, without any
measurability assumption on the fallback or selected E trajectories.

No everywhere measurability or MeasurePreserving structure is asserted for
the raw E map. Input-AE equality suffices for this pushforward law, but does
not supply forward-null images of arbitrary fallbacks or equality of their
literal raw-fiber sums. No such fiber or operator assertion is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open MeasureTheory
open scoped NNReal

noncomputable section

/-- Every raw E fallback is AE measurable for the original non-overlap
volume and pushes that SAME restricted volume to itself. Both statements
are derived from the actual original flow and proved E/O agreement. -/
theorem aemeasurable_and_map_extendedAEFlowMapWithFallback_restrict_nonoverlap
    {d N : ℕ} {epsilon originalBound : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (original : OriginalHardSphereFlowCertificate d N epsilon originalBound)
    (fallback : ℝ≥0 → Configuration d N → Configuration d N) (time : ℝ≥0) :
    AEMeasurable (input.extendedAERealization.flowMapWithFallback fallback time)
        (volume.restrict (nonoverlapSet d N epsilon)) ∧
      Measure.map (input.extendedAERealization.flowMapWithFallback fallback time)
        (volume.restrict (nonoverlapSet d N epsilon)) =
          volume.restrict (nonoverlapSet d N epsilon) := by
  let extension : Configuration d N → Configuration d N :=
    Function.extend
      ((↑) : OriginalRegularConfiguration d N epsilon original.exceptional →
        Configuration d N)
      (fun initial => (original.flow time initial : Configuration d N))
      (fun initial => initial)
  have measurableExtension : Measurable extension :=
    (MeasurableEmbedding.subtype_coe
      (measurableSet_originalRegularSet original.exceptional_closed)).measurable_extend
      (measurable_subtype_coe.comp (original.flow time).measurable) measurable_id
  have extensionRegular
      (initial : OriginalRegularConfiguration d N epsilon original.exceptional) :
      extension (initial : Configuration d N) =
        (original.flow time initial : Configuration d N) := by
    exact Function.extend_val_apply initial.property
  have originalVolume :
      Measure.map
        ((↑) : OriginalRegularConfiguration d N epsilon original.exceptional →
          Configuration d N)
        (originalRegularMeasure d N epsilon original.exceptional) =
          volume.restrict (nonoverlapSet d N epsilon) :=
    map_originalRegularMeasure_subtypeVal_eq_nonoverlapSet
      original.exceptional_closed original.exceptional_null
  have composition :
      extension ∘ ((↑) : OriginalRegularConfiguration d N epsilon original.exceptional →
        Configuration d N) =
      ((↑) : OriginalRegularConfiguration d N epsilon original.exceptional →
        Configuration d N) ∘ original.flow time :=
    funext extensionRegular
  have mapExtension :
      Measure.map extension (volume.restrict (nonoverlapSet d N epsilon)) =
        volume.restrict (nonoverlapSet d N epsilon) := by
    rw [← originalVolume,
      Measure.map_map measurableExtension measurable_subtype_coe,
      composition,
      ← Measure.map_map measurable_subtype_coe (original.flow time).measurable,
      (original.measurePreserving_flow time).map_eq]
  have equal : input.extendedAERealization.flowMapWithFallback fallback time =ᵐ[
      volume.restrict (nonoverlapSet d N epsilon)] extension := by
    apply (ae_restrict_iff' (measurableSet_nonoverlapSet d N epsilon)).mpr
    filter_upwards [input.ae_allFallbacks_extendedAEFlowMap_eq_originalFlow original]
      with initial agrees
    intro nonoverlap
    obtain ⟨outsideOriginal, reader⟩ := agrees nonoverlap
    exact (reader fallback time).trans
      (extensionRegular ⟨initial, ⟨nonoverlap, outsideOriginal⟩⟩).symm
  exact ⟨measurableExtension.aemeasurable.congr (Filter.EventuallyEq.symm equal),
    (Measure.map_congr equal).trans mapExtension⟩

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
