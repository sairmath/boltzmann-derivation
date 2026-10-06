module

public import Boltzmann.Molecule.Definition73RegularExtensionMeasurability
public import Boltzmann.Molecule.Definition75ConditionalKernelTimeRestriction

/-!
# Pointwise regular conditional-event integrals

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67, especially the conditional carriers in (7.10) and
(7.13). For every literal bottom configuration, the actual conditional
kernel restricted to a measurable full-state event reconstructs the raw
boundary kernel restricted to that same event.

Its mass is exactly the indicator of the existing existential regular-
extension bottom set. This coefficient is proved separately at every bottom
input from the actual raw zero/Dirac fiber classification. It is not inferred
from an aggregate identity, support alone, or a normalization hypothesis.
An arbitrary measurable real-time domain gives the corresponding literal
conditional integral, with strict and closed endpoints kept distinct.

All bottom ends, including empty ends, all original atoms and C/O kinds,
all real diameters and all dimensions remain. The regular-extension set
is not identified with the physical prescribed-dynamics indicator. No
global Delta identification, exceptional-set removal, ordinary conditional
volume replacement, or arbitrary fixed-end disintegration is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

private theorem rawBoundary_event_mass
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (states : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (hstates : MeasurableSet states)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom states =
      (definition73RegularExtensionBottomSet presentations epsilon states).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) bottom := by
  by_cases hexists : ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom : M.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, hbottom, hregular⟩ := hexists
    have hfiber := schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
      hpath presentations epsilon bottom state hbottom hregular
    by_cases hmem : state ∈ states
    · have hext : bottom ∈ definition73RegularExtensionBottomSet
          presentations epsilon states := ⟨state, hbottom, hregular, hmem⟩
      rw [hfiber, Measure.dirac_apply' state hstates]
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hext, Pi.one_apply]
    · have hnotext : bottom ∉ definition73RegularExtensionBottomSet
          presentations epsilon states := by
        intro hext
        have hmass :=
          (schedule.definition73RawBottomBoundaryKernel_apply_eq_one_iff_regularExtension
            hpath presentations epsilon states hstates bottom).mpr hext
        rw [hfiber, Measure.dirac_apply' state hstates] at hmass
        simp only [Set.indicator_of_notMem hmem, zero_ne_one] at hmass
      rw [hfiber, Measure.dirac_apply' state hstates]
      simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hnotext]
  · have hnotext : bottom ∉ definition73RegularExtensionBottomSet
        presentations epsilon states := by
      rintro ⟨state, hbottom, hregular, _⟩
      exact hexists ⟨state, hbottom, hregular⟩
    rw [schedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
      hpath presentations epsilon bottom hexists]
    simp [Set.indicator_of_notMem hnotext]

/-- Restrict the genuine conditional fiber by the literal pullback of a
measurable full-state event. Gluing reconstructs exactly the raw restricted
fiber without an additional support premise, preserving the restricted mass. -/
theorem definition75ConditionalIntegrationKernel_restrict_event_map_glue
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (states : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (hstates : MeasurableSet states) :
    ((schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom).restrict
      (definition75GlueBottomIntegration bottom ⁻¹' states)).map
        (definition75GlueBottomIntegration bottom) =
      (schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).restrict
        states := by
  rw [← Measure.restrict_map (measurable_definition75GlueBottomIntegration bottom) hstates,
    schedule.definition75ConditionalIntegrationKernel_map_glue
      hpath presentations epsilon bottom]

/-- For each bottom input, the restricted actual conditional mass is one
exactly on the existing regular-extension event, and zero outside it. The
coefficient comes from the actual zero/Dirac fibers, not an aggregate law. -/
theorem definition75ConditionalIntegrationKernel_restrict_event_mass
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (states : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (hstates : MeasurableSet states) :
    ((schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom).restrict
      (definition75GlueBottomIntegration bottom ⁻¹' states)) Set.univ =
        (definition73RegularExtensionBottomSet presentations epsilon states).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) bottom := by
  calc
    _ = (((schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom).restrict
        (definition75GlueBottomIntegration bottom ⁻¹' states)).map
          (definition75GlueBottomIntegration bottom)) Set.univ := by
      rw [Measure.map_apply (measurable_definition75GlueBottomIntegration bottom)
        MeasurableSet.univ, Set.preimage_univ]
    _ = ((schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).restrict
        states) Set.univ := by
      rw [schedule.definition75ConditionalIntegrationKernel_restrict_event_map_glue
        hpath presentations epsilon bottom states hstates]
    _ = schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom states :=
      Measure.restrict_apply_univ states
    _ = _ := rawBoundary_event_mass schedule hpath presentations epsilon states hstates bottom

/-- The literal conditional integral over any measurable real-time domain
is the regular-extension indicator for that same domain, pointwise at every
bottom. No strict/closed or no-tie replacement is made. -/
theorem setLIntegral_definition75ConditionalIntegrationKernel_time_eq_regularExtension
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (times : Set (Definition73RealAtomTimes M)) (htimes : MeasurableSet times) :
    ∫⁻ _ in (Prod.snd ⁻¹' times :
        Set (Definition75IntegrationPhaseTimeConfiguration d M)), (1 : ℝ≥0∞)
          ∂schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom =
      (definition73RegularExtensionBottomSet presentations epsilon
        (Prod.snd ⁻¹' times : Set (Definition73AllEdgeRealAssociatedVariables d M))).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) bottom := by
  have hpreimage : definition75GlueBottomIntegration bottom ⁻¹'
      (Prod.snd ⁻¹' times : Set (Definition73AllEdgeRealAssociatedVariables d M)) =
        (Prod.snd ⁻¹' times : Set (Definition75IntegrationPhaseTimeConfiguration d M)) := by
    ext phaseTimes
    change (definition75GlueBottomIntegration bottom phaseTimes).2 ∈ times ↔
      phaseTimes.2 ∈ times
    have htime : (definition75GlueBottomIntegration bottom phaseTimes).2 = phaseTimes.2 :=
      congrArg
        (fun pair : Definition73BottomEndPhaseConfiguration d M ×
          Definition75IntegrationPhaseTimeConfiguration d M ↦ pair.2.2)
        (definition75GlueBottomIntegration_coordinates bottom phaseTimes)
    rw [htime]
  rw [lintegral_one, ← hpreimage]
  exact schedule.definition75ConditionalIntegrationKernel_restrict_event_mass
    hpath presentations epsilon bottom
    (Prod.snd ⁻¹' times : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (htimes.preimage measurable_snd)

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
