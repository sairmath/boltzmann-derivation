module

public import Boltzmann.Molecule.Definition73ODeletionLiteralBottomWeight
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral
public import Boltzmann.Molecule.Definition73LiteralRegularIntegrabilityEquivalence
public import Boltzmann.Molecule.Definition73ODeletionFullRegularDomination

/-!
# Actual literal-Q regular deletion: events, lower integrals and L1

Locked source: arXiv:2408.07818v3, (3.9) and (7.5)--(7.8),
printed pp. 32--33 and 64--67; Proposition 8.13 and its proof, p. 72.

A complete original regular extension in the whole strict time domain
gives the actual retained target extension at the precisely mapped bottom.
Ordinary volume on this actual existential event is therefore dominated
by target event volume under the proved volume-preserving chart. No
physical-indicator substitution or integral-bound assumption is used.

The constructed initial-link factor and exact literal bottom-weight
identity apply to the EXISTING equation-(7.8) input, including its printed
minus shifts, all absolute density factors, empty ends and both initial-link
boundary choices. This removes the earlier requirement to separately prove
that the observable descends along deletion. Target event L1 supplies
source event L1; the exact original-carrier criterion supplies source
literal-Q L1 from target literal-Q L1 against the genuine regular measure.

The resulting lower associated comparison retains the literal integer
epsilon factor with no loss. Infinite lower integrals and every real
epsilon are allowed; it is ofReal of the complete original real input.
The full-real consumer requires source fullness and derives target
fullness. The event and weight results do not assume fullness.

These are regular-only all-bottom integrals, not unrestricted Delta,
arbitrary fixed-end disintegration, physical prescribed-history acceptance
or full Proposition 8.13. Positive-time target L1 itself is not constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

attribute [local instance 100] Fintype.ofFinite

/-- A whole-domain regular source extension gives a genuine target
extension with exactly the mapped bottom, not just matching total mass. -/
theorem definition73RegularTimeExtensionBottomSet_subset_preimage
    (deletion : ODeletion source target)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) :
    definition73RegularTimeExtensionBottomSet (d := d) sourcePresentations epsilon
        (definition73RealAssociatedTimeDomain source.layers tau) ⊆
      deletion.definition73BottomPhaseMeasurableEquiv d ⁻¹'
        definition73RegularTimeExtensionBottomSet targetPresentations epsilon
          (definition73RealAssociatedTimeDomain target.layers tau) := by
  rintro bottom ⟨state, hbottom, hregular, htime⟩
  refine ⟨deletion.definition73RealAssociatedStateTransport state, ?_, ?_, ?_⟩
  · rw [deletion.definition73BottomPhaseRestriction_stateTransport_of_regular
      sourcePresentations epsilon state hregular, hbottom]
  · exact deletion.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
      sourcePresentations targetPresentations epsilon state hregular
  · exact deletion.definition73RealAtomTimesTransport_mem_realAssociatedTimeDomain tau state.2 htime

/-- Original ordinary volume on the literal regular-extension event is
dominated by target event volume under the genuine bottom chart. -/
theorem definition73RegularBottomEventVolume_map_le
    (deletion : ODeletion source target)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) :
    ((volume : Measure (Definition73BottomEndPhaseConfiguration d source.incidence)).restrict
      (definition73RegularTimeExtensionBottomSet sourcePresentations epsilon
        (definition73RealAssociatedTimeDomain source.layers tau))).map
      (deletion.definition73BottomPhaseMeasurableEquiv d) ≤
    (volume : Measure (Definition73BottomEndPhaseConfiguration d target.incidence)).restrict
      (definition73RegularTimeExtensionBottomSet targetPresentations epsilon
        (definition73RealAssociatedTimeDomain target.layers tau)) := by
  have first := Measure.map_mono
    (Measure.restrict_mono_set
      (volume : Measure (Definition73BottomEndPhaseConfiguration d source.incidence))
      (deletion.definition73RegularTimeExtensionBottomSet_subset_preimage
        sourcePresentations targetPresentations epsilon tau))
    (deletion.definition73BottomPhaseMeasurableEquiv d).measurable
  rw [← (deletion.definition73BottomPhaseMeasurableEquiv d).restrict_map,
    (deletion.measurePreserving_definition73BottomPhaseMeasurableEquiv d).map_eq] at first
  exact first

/-- Actual target-event L1 gives source-event L1 for the entire original
weight. No stronger global phase-space integrability is required. -/
theorem integrableOn_definition73LiteralEquation78BottomWeight_of_target
    (deletion : ODeletion source target) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) deletion.sourceWellFormed labels epsilon)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (hQ : IntegrableOn
      (definition73LiteralEquation78BottomWeight
        (by simpa only [← deletion.bounds_eq] using lowest)
        (deletion.definition73TransportNormalizedLineLabeling labels) tau fA
        (deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor))
      (definition73RegularTimeExtensionBottomSet targetPresentations epsilon
        (definition73RealAssociatedTimeDomain target.layers tau)) volume) :
    IntegrableOn (definition73LiteralEquation78BottomWeight lowest labels tau fA factor)
      (definition73RegularTimeExtensionBottomSet sourcePresentations epsilon
        (definition73RealAssociatedTimeDomain source.layers tau)) volume := by
  have pulled := (Integrable.mono_measure hQ
    (deletion.definition73RegularBottomEventVolume_map_le
      sourcePresentations targetPresentations epsilon tau)).comp_measurable
    (deletion.definition73BottomPhaseMeasurableEquiv d).measurable
  have weightEq :
      definition73LiteralEquation78BottomWeight
        (by simpa only [← deletion.bounds_eq] using lowest)
        (deletion.definition73TransportNormalizedLineLabeling labels) tau fA
        (deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor) ∘
        deletion.definition73BottomPhaseMeasurableEquiv d =
      definition73LiteralEquation78BottomWeight lowest labels tau fA factor := by
    funext bottom
    exact deletion.definition73LiteralEquation78BottomWeight_bottomPhaseMeasurableEquiv
      lowest labels tau fA epsilon factor bottom
  rwa [weightEq] at pulled

/-- Target integrability of the genuine literal Q supplies source
integrability against its actual singular regular measure. -/
theorem integrable_definition73RealTimeZeroExtension_literalEquation78_of_target
    (deletion : ODeletion source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) deletion.sourceWellFormed labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (hQ : Integrable (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input (deletion.target_isFull hfull)
        (by simpa only [← deletion.bounds_eq] using lowest)
        (deletion.definition73TransportNormalizedLineLabeling labels) tau fA
        (deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor)))
      (targetSchedule.definition73FullRegularAssociatedMeasure (deletion.target_isFull hfull)
        deletion.targetWellFormed.linePathWellFormed targetPresentations epsilon)) :
    Integrable (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull lowest labels tau fA factor))
      (sourceSchedule.definition73FullRegularAssociatedMeasure hfull
        deletion.sourceWellFormed.linePathWellFormed sourcePresentations epsilon) := by
  have sourceIff := sourceSchedule.integrable_definition73RealTimeZeroExtension_literalEquation78_iff_bottomEvent
    hfull lowest labels tau fA factor sourcePresentations
  have targetIff := targetSchedule.integrable_definition73RealTimeZeroExtension_literalEquation78_iff_bottomEvent
    (deletion.target_isFull hfull) (by simpa only [← deletion.bounds_eq] using lowest)
    (deletion.definition73TransportNormalizedLineLabeling labels) tau fA
    (deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor) targetPresentations
  have sameSource : Fintype.ofFinite source.incidence.BottomEnd =
      Subtype.fintype source.incidence.IsBottomEnd := Subsingleton.elim _ _
  have sameTarget : Fintype.ofFinite target.incidence.BottomEnd =
      Subtype.fintype target.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [sameSource] at sourceIff
  rw [sameTarget] at targetIff
  exact sourceIff.mpr
    (deletion.integrableOn_definition73LiteralEquation78BottomWeight_of_target
      lowest labels tau fA epsilon factor sourcePresentations targetPresentations (targetIff.mp hQ))

/-- The existing literal (7.8) input itself satisfies the regular-only
deletion comparison. Neither an observable-descent nor a link-factor
alignment premise is added. Both complete strict time domains remain. -/
theorem definition73FullRegularAssociatedLIntegral_literalEquation78_le
    (deletion : ODeletion source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) deletion.sourceWellFormed labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        deletion.sourceWellFormed.linePathWellFormed sourcePresentations epsilon
        (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input hfull lowest labels tau fA factor) input)) ≤
      targetSchedule.definition73FullRegularAssociatedLIntegral (deletion.target_isFull hfull)
        deletion.targetWellFormed.linePathWellFormed targetPresentations epsilon
        (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input (deletion.target_isFull hfull)
            (by simpa only [← deletion.bounds_eq] using lowest)
            (deletion.definition73TransportNormalizedLineLabeling labels) tau fA
            (deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor)) input)) := by
  let targetLowest : 1 ≤ target.layers.bounds.ellLo :=
    by simpa only [← deletion.bounds_eq] using lowest
  let targetFactor := deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor
  let targetWeight := definition73LiteralEquation78BottomWeight targetLowest
    (deletion.definition73TransportNormalizedLineLabeling labels) tau fA targetFactor
  have targetWeightMeasurable : Measurable targetWeight :=
    measurable_definition73LiteralEquation78BottomWeight targetLowest
      (deletion.definition73TransportNormalizedLineLabeling labels) tau fA targetFactor
  have targetWeightNonnegativeMeasurable : Measurable
      (fun bottom => ENNReal.ofReal (targetWeight bottom)) :=
    ENNReal.measurable_ofReal.comp targetWeightMeasurable
  rw [sourceSchedule.definition73FullRegularAssociatedLIntegral_literalEquation78
      hfull lowest labels tau fA factor sourcePresentations,
    targetSchedule.definition73FullRegularAssociatedLIntegral_literalEquation78
      (deletion.target_isFull hfull) targetLowest
      (deletion.definition73TransportNormalizedLineLabeling labels) tau fA targetFactor targetPresentations,
    deletion.definition73AssociatedEpsilonFactor_eq_of_full d hfull epsilon]
  apply mul_le_mul_right
  have sameSource : Fintype.ofFinite source.incidence.BottomEnd =
      Subtype.fintype source.incidence.IsBottomEnd := Subsingleton.elim _ _
  have sameTarget : Fintype.ofFinite target.incidence.BottomEnd =
      Subtype.fintype target.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [sameSource, sameTarget]
  have weightEq : (fun bottom : Definition73BottomEndPhaseConfiguration d source.incidence =>
      ENNReal.ofReal (definition73LiteralEquation78BottomWeight lowest labels tau fA factor bottom)) =
    fun bottom => ENNReal.ofReal (targetWeight (deletion.definition73BottomPhaseMeasurableEquiv d bottom)) := by
    funext bottom
    exact congrArg ENNReal.ofReal
      (deletion.definition73LiteralEquation78BottomWeight_bottomPhaseMeasurableEquiv
        lowest labels tau fA epsilon factor bottom).symm
  rw [weightEq, ← lintegral_map targetWeightNonnegativeMeasurable
    (deletion.definition73BottomPhaseMeasurableEquiv d).measurable]
  exact lintegral_mono'
    (deletion.definition73RegularBottomEventVolume_map_le
      sourcePresentations targetPresentations epsilon tau) le_rfl

end

end Boltzmann.Molecule.ODeletion
