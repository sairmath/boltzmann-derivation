module

public import Boltzmann.Molecule.Definition73RegularExtensionMeasurability
public import Boltzmann.Molecule.Definition73ScheduledRegularJointMeasure

/-!
# Definition 7.3: exact weighted integrals over regular extensions

Locked source: arXiv:2408.07818v3, Definition 7.3 and the bottom-conditioned
construction used in Proposition 7.5, printed pages 64--67.

For an arbitrary measurable event on the actual complete all-edge/time
state, integrate a measurable nonnegative weight depending only on the
literal bottom phases against the actual regular joint measure. The result
is precisely the integral of that weight against ordinary bottom phase
volume restricted to the existing existential regular-extension set.
Equivalently, restricting the actual joint measure to the event and then
reading all bottom phases gives exactly that restricted bottom volume.

The exact one-or-zero coefficient follows from the already proved actual
Dirac/zero fibers. It is not supplied as a normalization premise or inferred
from contact support alone. All bottom ends, including empty ends, remain
integrated, while the conditional output retains its genuine singular law.
Weights and integrals may be infinite. Measurable strict, closed, or ordered
time events may be used literally, without identifying different endpoint
conventions. No physical molecule indicator, arbitrary fixed-end integral,
global Delta identification, or Proposition 7.5 conclusion is asserted.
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

-- The literal bottom-end carrier is already finite; retain its actual
-- ordinary finite-product phase volume without choosing a new measure.
attribute [local instance 2000] Fintype.ofFinite

/-- The actual joint event integral of a bottom-only weight is the same
weight integrated over precisely the bottoms admitting a regular extension
inside that event. Infinite nonnegative weights and integrals are allowed. -/
theorem setLIntegral_definition73ScheduledRegularJointMeasure_bottomWeight
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (states : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (hstates : MeasurableSet states)
    (weight : Definition73BottomEndPhaseConfiguration d M → ℝ≥0∞)
    (hweight : Measurable weight) :
    ∫⁻ state in states, weight (definition73BottomEndPhaseRestriction state.1)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ bottom in definition73RegularExtensionBottomSet presentations epsilon states,
        weight bottom ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  have hreader : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
      definition73BottomEndPhaseRestriction state.1) :=
    measurable_definition73BottomEndPhaseRestriction.comp measurable_fst
  have htest : Measurable (states.indicator (fun state ↦
      weight (definition73BottomEndPhaseRestriction state.1))) :=
    (hweight.comp hreader).indicator hstates
  calc
    _ = ∫⁻ state, states.indicator
        (fun state ↦ weight (definition73BottomEndPhaseRestriction state.1)) state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon :=
      (lintegral_indicator hstates _).symm
    _ = ∫⁻ bottom, ∫⁻ state, states.indicator
        (fun state ↦ weight (definition73BottomEndPhaseRestriction state.1)) state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) :=
      schedule.lintegral_definition73ScheduledRegularJointMeasure presentations epsilon htest
    _ = ∫⁻ bottom,
        (definition73RegularExtensionBottomSet presentations epsilon states).indicator
          weight bottom ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
      apply lintegral_congr
      intro bottom
      by_cases hexists : ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
          definition73BottomEndPhaseRestriction state.1 = bottom ∧
            ∀ atom : M.Atom,
              state ∈ (presentations atom).definition73RegularContactStateSet epsilon
      · obtain ⟨state, hbottom, hregular⟩ := hexists
        have hfiber := schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
          hpath presentations epsilon bottom state hbottom hregular
        rw [hfiber, lintegral_dirac]
        by_cases hmem : state ∈ states
        · have hext : bottom ∈ definition73RegularExtensionBottomSet
              presentations epsilon states := ⟨state, hbottom, hregular, hmem⟩
          simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hext, hbottom]
        · have hnotext : bottom ∉ definition73RegularExtensionBottomSet
              presentations epsilon states := by
            intro hext
            have hmass :=
              (schedule.definition73RawBottomBoundaryKernel_apply_eq_one_iff_regularExtension
                hpath presentations epsilon states hstates bottom).mpr hext
            rw [hfiber, Measure.dirac_apply' state hstates] at hmass
            simp only [Set.indicator_of_notMem hmem, zero_ne_one] at hmass
          simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hnotext]
      · have hnotext : bottom ∉ definition73RegularExtensionBottomSet
            presentations epsilon states := by
          rintro ⟨state, hbottom, hregular, _⟩
          exact hexists ⟨state, hbottom, hregular⟩
        rw [schedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
          hpath presentations epsilon bottom hexists, lintegral_zero_measure,
          Set.indicator_of_notMem hnotext]
    _ = _ := lintegral_indicator
      (schedule.measurableSet_definition73RegularExtensionBottomSet
        hpath presentations epsilon states hstates) weight

/-- The literal bottom pushforward of the actual joint measure restricted
to a measurable state event is ordinary all-bottom phase volume restricted
to exactly the existential regular-extension event. No conditional-volume
replacement or physical indicator is involved. -/
theorem definition73ScheduledRegularJointMeasure_restrict_map_bottom
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (states : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (hstates : MeasurableSet states) :
    ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
        states).map
          (fun state ↦ definition73BottomEndPhaseRestriction state.1) =
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M)).restrict
        (definition73RegularExtensionBottomSet presentations epsilon states) := by
  apply Measure.ext_of_lintegral _
  intro weight hweight
  exact (lintegral_map hweight
    (measurable_definition73BottomEndPhaseRestriction.comp measurable_fst)).trans
      (schedule.setLIntegral_definition73ScheduledRegularJointMeasure_bottomWeight
        hpath presentations epsilon states hstates weight hweight)

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
