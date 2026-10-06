module

public import Boltzmann.Molecule.IndependentGrowingPrefixLiveDomination
public import Boltzmann.Molecule.Definition73RegularPrefixDirac

/-!
# Uniform null avoidance for two independent genuine growing prefixes

Locked source: arXiv:2408.07818v3, Definition 5.1(3), Definition 5.3,
Definition 7.3 and the local calculation (7.15). The proved joint live
domination of two independent stopped kernels implies that a measurable
ordinary all-line PRODUCT-volume null set has zero joint prefix fiber mass
at almost every pair of original bottom configurations.

The exceptional bottom set is fixed BEFORE quantifying over both complete
original all-edge/time states. Each state need only be regular at its own
visited atoms. The actual two prefix fibers are individually proved Dirac;
their actual parallel kernel is therefore Dirac at the pair of the SAME
state prefixes. No joint Dirac or joint domination premise is added.

All original bottom, live and recorded phase/time coordinates remain,
including empty lines and independent stopping counts. No measurable
state selection, existential-projection measurability, uncountable
intersection, Markov normalization, physical trajectory, contact-nullity
or independent-subset/union-flow identity is asserted. The physical
initial-coordinate and actual edge-piece adapters are separate tasks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

/-- At almost every pair of ORIGINAL bottoms, every pair of compatible
states regular on their own prefixes avoids the supplied joint live null
set. Both state quantifiers occur AFTER the one joint AE quantifier. -/
theorem ae_definition73IndependentGrowingLiveReaders_notMem_of_volume_null
    {firstMolecule secondMolecule : RawIncidence} {d : ℕ}
    (firstSchedule : firstMolecule.Definition73AtomLinearization)
    (secondSchedule : secondMolecule.Definition73AtomLinearization)
    (firstPath : firstMolecule.LinePathWellFormed)
    (secondPath : secondMolecule.LinePathWellFormed)
    (firstPresentations : firstMolecule.Definition73AtomBranchPresentationFamily)
    (secondPresentations : secondMolecule.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (firstCount secondCount : ℕ)
    (hfirst : firstCount ≤ firstMolecule.atomCount)
    (hsecond : secondCount ≤ secondMolecule.atomCount)
    (nullSet : Set (Definition73LinePhaseConfiguration d firstMolecule ×
      Definition73LinePhaseConfiguration d secondMolecule))
    (hmeas : MeasurableSet nullSet)
    (hnull : ((volume : Measure (Definition73LinePhaseConfiguration d firstMolecule)).prod
      (volume : Measure (Definition73LinePhaseConfiguration d secondMolecule))) nullSet = 0) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d firstMolecule ×
        Definition73BottomEndPhaseConfiguration d secondMolecule
      ∂((volume : Measure (Definition73BottomEndPhaseConfiguration d firstMolecule)).prod
        (volume : Measure (Definition73BottomEndPhaseConfiguration d secondMolecule))),
      ∀ (firstState : Definition73AllEdgeRealAssociatedVariables d firstMolecule)
        (secondState : Definition73AllEdgeRealAssociatedVariables d secondMolecule),
        definition73BottomEndPhaseRestriction firstState.1 = bottom.1 →
        definition73BottomEndPhaseRestriction secondState.1 = bottom.2 →
        (∀ atom : firstMolecule.Atom, (firstSchedule.indexOf atom).val < firstCount →
          firstState ∈ (firstPresentations atom).definition73RegularContactStateSet epsilon) →
        (∀ atom : secondMolecule.Atom, (secondSchedule.indexOf atom).val < secondCount →
          secondState ∈ (secondPresentations atom).definition73RegularContactStateSet epsilon) →
        (firstSchedule.definition73GrowingLivePhaseReader
            firstPath firstPresentations firstCount hfirst
            (firstSchedule.definition73GrowingHistoryPrefixProjection hfirst
              (definition73AtomOutputHistoryMeasurableEquiv
                firstPath firstPresentations firstState)),
          secondSchedule.definition73GrowingLivePhaseReader
            secondPath secondPresentations secondCount hsecond
            (secondSchedule.definition73GrowingHistoryPrefixProjection hsecond
              (definition73AtomOutputHistoryMeasurableEquiv
                secondPath secondPresentations secondState))) ∉ nullSet := by
  let firstKernel := firstSchedule.definition73GrowingHistoryPrefixKernel
    (d := d) firstPath firstPresentations epsilon firstCount hfirst
  let secondKernel := secondSchedule.definition73GrowingHistoryPrefixKernel
    (d := d) secondPath secondPresentations epsilon secondCount hsecond
  letI : IsSFiniteKernel firstKernel :=
    firstSchedule.isSFiniteKernel_definition73GrowingHistoryPrefixKernel
      firstPath firstPresentations epsilon firstCount hfirst
  letI : IsSFiniteKernel secondKernel :=
    secondSchedule.isSFiniteKernel_definition73GrowingHistoryPrefixKernel
      secondPath secondPresentations epsilon secondCount hsecond
  let kernel := firstKernel ∥ₖ secondKernel
  let input :=
    (volume : Measure (Definition73BottomEndPhaseConfiguration d firstMolecule)).prod
      (volume : Measure (Definition73BottomEndPhaseConfiguration d secondMolecule))
  let live := Prod.map
    (firstSchedule.definition73GrowingLivePhaseReader
      (d := d) firstPath firstPresentations firstCount hfirst)
    (secondSchedule.definition73GrowingLivePhaseReader
      (d := d) secondPath secondPresentations secondCount hsecond)
  have liveMeasurable : Measurable live :=
    (firstSchedule.measurable_definition73GrowingLivePhaseReader
      firstPath firstPresentations firstCount hfirst).prodMap
        (secondSchedule.measurable_definition73GrowingLivePhaseReader
          secondPath secondPresentations secondCount hsecond)
  have eventMeasurable : MeasurableSet (live ⁻¹' nullSet) := hmeas.preimage liveMeasurable
  have dominated : (kernel ∘ₘ input).map live ≤
      (volume : Measure (Definition73LinePhaseConfiguration d firstMolecule)).prod
        (volume : Measure (Definition73LinePhaseConfiguration d secondMolecule)) :=
    definition73IndependentGrowingPrefixes_live_le_volume
      firstSchedule secondSchedule firstPath secondPath firstPresentations secondPresentations
      hd hepsilon firstCount secondCount hfirst hsecond
  have mappedNull : ((kernel ∘ₘ input).map live) nullSet = 0 :=
    le_antisymm ((dominated nullSet).trans_eq hnull) bot_le
  have integratedNull : (∫⁻ bottom, kernel bottom (live ⁻¹' nullSet) ∂input) = 0 := by
    rw [Measure.map_apply liveMeasurable hmeas,
      Measure.bind_apply eventMeasurable kernel.aemeasurable] at mappedNull
    exact mappedNull
  have fibersNull :=
    (lintegral_eq_zero_iff (kernel.measurable_coe eventMeasurable)).mp integratedNull
  filter_upwards [fibersNull] with bottom fiberNull
  intro firstState secondState firstBoundary secondBoundary firstRegular secondRegular member
  let firstPrefix := firstSchedule.definition73GrowingHistoryPrefixProjection hfirst
    (definition73AtomOutputHistoryMeasurableEquiv firstPath firstPresentations firstState)
  let secondPrefix := secondSchedule.definition73GrowingHistoryPrefixProjection hsecond
    (definition73AtomOutputHistoryMeasurableEquiv secondPath secondPresentations secondState)
  have firstDirac : firstKernel bottom.1 = Measure.dirac firstPrefix := by
    simpa only [firstKernel, firstPrefix, firstBoundary] using
      firstSchedule.definition73GrowingHistoryPrefixKernel_eq_dirac_of_regularPrefix
        firstPath firstPresentations epsilon firstState firstCount hfirst firstRegular
  have secondDirac : secondKernel bottom.2 = Measure.dirac secondPrefix := by
    simpa only [secondKernel, secondPrefix, secondBoundary] using
      secondSchedule.definition73GrowingHistoryPrefixKernel_eq_dirac_of_regularPrefix
        secondPath secondPresentations epsilon secondState secondCount hsecond secondRegular
  have exactFiber : kernel bottom = Measure.dirac (firstPrefix, secondPrefix) := by
    change (firstKernel ∥ₖ secondKernel) bottom = _
    rw [Kernel.parallelComp_apply, firstDirac, secondDirac, Measure.dirac_prod_dirac]
  have inEvent : (firstPrefix, secondPrefix) ∈ live ⁻¹' nullSet := member
  rw [exactFiber, Measure.dirac_apply_of_mem inEvent] at fiberNull
  exact one_ne_zero fiberNull

end

end Boltzmann.Molecule
