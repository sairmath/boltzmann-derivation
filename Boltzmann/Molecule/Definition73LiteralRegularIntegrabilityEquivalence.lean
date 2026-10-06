module

public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral
public import Boltzmann.Molecule.Definition73RegularExtensionIntegral

/-!
# Exact ordinary-bottom integrability criterion for the literal regular input

Locked source: arXiv:2408.07818v3, COMPLETE Definition 7.3, Remark 7.4,
Proposition 7.5 and Remarks 7.6--7.7, printed pages 64--67. The original
literal equation-(7.8) input is retained on the full real associated
carrier, with its printed minus shift, pointwise absolute density factors,
actual initial-link factor and the WHOLE strict source time domain.

The actual full regular measure, restricted to any measurable original
time event and then mapped to ALL original bottom phases, is ordinary
bottom volume restricted to the exact complete regular-extension event.
This follows through the existing full-real chart and the independently
proved zero-or-Dirac fibers. No measure is replaced by ambient volume.

Consequently original literal-input integrability is EQUIVALENT to the
actual bottom weight being integrable on that precise existential event.
The real regular associated integral then uses this equivalent condition
instead of assuming original-carrier L1 separately. This is not global
bottom integrability or phase L1 of each one-particle density; neither is
assumed or derived. In particular no spatial decay is inferred from a
velocity-only Maxwellian bound.

Every real epsilon, natural dimension, empty atom carrier and empty bottom
end is retained. Fullness and positive lowest layer are exactly the
existing input-coordinate premises. There is no positivity assumption on
epsilon, epsilon-factor cancellation, compact-support assumption, physical
oracle, prescribed-dynamics identity, unrestricted Delta or Proposition 7.5
closure. Integrability on the actual regular-extension event remains the
same unresolved analytic condition, now on its exact ordinary-volume
carrier rather than on a replacement or stronger domain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

attribute [local instance 2000] Fintype.ofFinite

variable {M : RawIncidence} {d : ℕ}

/-- Reading the original bottom phases from the actual full regular
measure restricted to an arbitrary measurable REAL time event gives
ordinary all-bottom volume on exactly its complete regular-extension set.
The time tuple and every bottom end are unchanged. -/
theorem definition73FullRegularAssociatedMeasure_restrict_time_map_bottom
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (timeSet : Set (Definition73RealAtomTimes M)) (htimeSet : MeasurableSet timeSet) :
    ((schedule.definition73FullRegularAssociatedMeasure
      (d := d) hfull hpath presentations epsilon).restrict
        ((Prod.snd : Definition73RealAssociatedVariables d M →
          Definition73RealAtomTimes M) ⁻¹' timeSet)).map
        (fun input ↦ definition73BottomEndPhaseRestriction
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input).1) =
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M)).restrict
        (definition73RegularTimeExtensionBottomSet presentations epsilon timeSet) := by
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (d := d) hfull
  let sourceMeasure := schedule.definition73FullRegularAssociatedMeasure
    (d := d) hfull hpath presentations epsilon
  let states : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    Prod.snd ⁻¹' timeSet
  let reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73BottomEndPhaseConfiguration d M :=
    fun state ↦ definition73BottomEndPhaseRestriction state.1
  have hreader : Measurable reader :=
    measurable_definition73BottomEndPhaseRestriction.comp measurable_fst
  have sourceMap : sourceMeasure.map chart =
      schedule.definition73ScheduledRegularJointMeasure presentations epsilon :=
    schedule.definition73FullRegularAssociatedMeasure_map_allEdge
      hfull hpath presentations epsilon
  change ((sourceMeasure.restrict (chart ⁻¹' states)).map (reader ∘ chart)) = _
  rw [← Measure.map_map hreader chart.measurable,
    ← chart.restrict_map sourceMeasure states, sourceMap]
  exact schedule.definition73ScheduledRegularJointMeasure_restrict_map_bottom
    hpath presentations epsilon states (htimeSet.preimage measurable_snd)

variable {data : MoleculeData} {wellFormed : data.WellFormed} {epsilon : ℝ}

/-- The existing original real-time literal input is integrable for the
actual singular regular measure EXACTLY when its unchanged bottom weight
is integrable over the complete regular-extension event in the whole real
source domain. No global phase or bottom L1 assumption is inserted. -/
theorem integrable_definition73RealTimeZeroExtension_literalEquation78_iff_bottomEvent
    (schedule : data.incidence.Definition73AtomLinearization) (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    Integrable
        (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input hfull lowestLayerPositive
            labels tau fA initialLinks))
        (schedule.definition73FullRegularAssociatedMeasure hfull
          wellFormed.linePathWellFormed presentations epsilon) ↔
      IntegrableOn
        (definition73LiteralEquation78BottomWeight
          lowestLayerPositive labels tau fA initialLinks)
        (definition73RegularTimeExtensionBottomSet presentations epsilon
          (definition73RealAssociatedTimeDomain data.layers tau))
        (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) := by
  let sourceMeasure := schedule.definition73FullRegularAssociatedMeasure
    (d := d) hfull wellFormed.linePathWellFormed presentations epsilon
  let states : Set (Definition73RealAssociatedVariables d data.incidence) :=
    Prod.snd ⁻¹' definition73RealAssociatedTimeDomain data.layers tau
  let bottomEvent := definition73RegularTimeExtensionBottomSet
    (d := d) presentations epsilon (definition73RealAssociatedTimeDomain data.layers tau)
  let reader : Definition73RealAssociatedVariables d data.incidence →
      Definition73BottomEndPhaseConfiguration d data.incidence :=
    fun input ↦ definition73BottomEndPhaseRestriction
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input).1
  let weight := definition73LiteralEquation78BottomWeight
    lowestLayerPositive labels tau fA initialLinks
  have hstates : MeasurableSet states :=
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      measurable_snd
  have hreader : Measurable reader :=
    (measurable_definition73BottomEndPhaseRestriction.comp measurable_fst).comp
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable
  have hweight : Measurable weight :=
    measurable_definition73LiteralEquation78BottomWeight
      lowestLayerPositive labels tau fA initialLinks
  have input_eq : definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull lowestLayerPositive
        labels tau fA initialLinks) = states.indicator (weight ∘ reader) := by
    funext input
    rw [definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight
      hfull lowestLayerPositive labels tau fA initialLinks]
    rfl
  have bottomMap : (sourceMeasure.restrict states).map reader =
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)).restrict
        bottomEvent :=
    schedule.definition73FullRegularAssociatedMeasure_restrict_time_map_bottom
      hfull wellFormed.linePathWellFormed presentations epsilon
      (definition73RealAssociatedTimeDomain data.layers tau)
      (measurableSet_definition73RealAssociatedTimeDomain data.layers tau)
  rw [input_eq, integrable_indicator_iff hstates]
  change Integrable (weight ∘ reader) (sourceMeasure.restrict states) ↔
    Integrable weight
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)).restrict
        bottomEvent)
  have result := integrable_map_measure
    (μ := sourceMeasure.restrict states) hweight.aestronglyMeasurable hreader.aemeasurable
  rw [bottomMap] at result
  exact result.symm

/-- The existing real regular associated functional has its exact literal
bottom-event formula under precisely the equivalent ordinary-bottom event
integrability condition. Original-carrier L1 is DERIVED by the preceding
equivalence; the source epsilon factor and real input are unchanged. -/
theorem definition73FullRegularAssociatedIntegral_literalEquation78_of_bottomEvent_integrable
    (schedule : data.incidence.Definition73AtomLinearization) (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hweight : IntegrableOn
      (definition73LiteralEquation78BottomWeight
        lowestLayerPositive labels tau fA initialLinks)
      (definition73RegularTimeExtensionBottomSet presentations epsilon
        (definition73RealAssociatedTimeDomain data.layers tau))
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))) :
    schedule.definition73FullRegularAssociatedIntegral hfull wellFormed.linePathWellFormed
        presentations epsilon (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input hfull lowestLayerPositive
            labels tau fA initialLinks)) =
      definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ bottom in definition73RegularTimeExtensionBottomSet presentations epsilon
            (definition73RealAssociatedTimeDomain data.layers tau),
          definition73LiteralEquation78BottomWeight
            lowestLayerPositive labels tau fA initialLinks bottom
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) := by
  exact schedule.definition73FullRegularAssociatedIntegral_literalEquation78
    hfull lowestLayerPositive labels tau fA initialLinks presentations
    ((schedule.integrable_definition73RealTimeZeroExtension_literalEquation78_iff_bottomEvent
      hfull lowestLayerPositive labels tau fA initialLinks presentations).mpr hweight)

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
