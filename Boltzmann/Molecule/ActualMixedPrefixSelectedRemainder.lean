module

public import Boltzmann.Molecule.ActualLiteralMixedNormalAngular
public import Boltzmann.Molecule.NormalizedSelectedPairingTonelli
public import Boltzmann.Molecule.ActualSelectedSpineIncomingNormalization

/-!
# Actual mixed prefix outside a selected normalized native remainder

The EXISTING mixed C/O normal prefix restores its complete current state
and contributes exactly one flux per prefix atom. Its actual remainder
is the EXISTING FreeSpine, now consumed with any existing selected O Mask.
All unselected native kernels remain in their original recursive order,
with their current copied boundaries and their own epsilon factors.

Both geometric choice families precede dimension, epsilon and the whole
test. The original normalization telescopes to the actual remainder's
factor, which is distributed by the existing normalizedPairing theorem.
Joint prefix/O-angle measurability is proved from the full restored test.
There is no source, matching, continuation-measurability or mass premise.

This combines finite mixed normal-prefix and separated O-tail coverage;
it does not insert kept-two gaps between C-prefix nodes, implement the
C844 retained-fixed-tree splice, or claim unrestricted (9.66)/P8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedPrefixSelectedRemainder

open Classical MeasureTheory
open ActualProfileCutTree ActualMixedNormalAngularPrefix
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- The actual prefix flux and complete restoration stay INSIDE the same
normalized selected remainder, including every kept native operator. -/
def selectedRemainderPairing
    (chain : Prefix tree)
    (mask : ActualSelectedFreeSpineAngular.Mask (remainderSpine chain))
    (prefixChoices : Choices chain)
    (selectedChoices : ActualSelectedFreeSpineAngular.Choices mask)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (thetaPrefix : Angles chain d)
    (thetaO : ActualSelectedFreeSpineAngular.Angles mask d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  ActualSelectedSpineNormalization.normalizedPairing mask selectedChoices
    (remainderFull chain full) d epsilon thetaO
    (fun state => fluxProduct chain d full prefixChoices epsilon state thetaPrefix *
      Q (restorePrefix chain d full prefixChoices epsilon state thetaPrefix))

private theorem measurable_prefixTest
    (chain : Prefix tree) (prefixChoices : Choices chain)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    Measurable (fun point : Angles chain d ×
        Definition73AllEdgeRealAssociatedVariables d (remainderData chain).incidence =>
      fluxProduct chain d full prefixChoices epsilon point.2 point.1 *
        Q (restorePrefix chain d full prefixChoices epsilon point.2 point.1)) :=
  ((measurable_fluxProduct chain d epsilon full prefixChoices).comp measurable_swap).mul
    (hQ.comp ((measurable_restorePrefix chain d epsilon full prefixChoices).comp measurable_swap))

/-- Joint measurability keeps the selected prefix AND O angles. It is
proved for the actual full continuation, not supplied by the caller. -/
theorem measurable_selectedRemainderPairing
    (chain : Prefix tree)
    (mask : ActualSelectedFreeSpineAngular.Mask (remainderSpine chain))
    (prefixChoices : Choices chain)
    (selectedChoices : ActualSelectedFreeSpineAngular.Choices mask)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    Measurable (fun point : Angles chain d × ActualSelectedFreeSpineAngular.Angles mask d =>
      selectedRemainderPairing chain mask prefixChoices selectedChoices full d epsilon
        point.1 point.2 Q) :=
  ReviewerC845NormalizedPairingTonelli.measurable_normalizedPairing_parameter
    mask d epsilon (remainderFull chain full) selectedChoices
    (measurable_prefixTest chain prefixChoices full d epsilon hQ)

/-- The original source feeds the finite mixed prefix and the independently
normalized selected native remainder. Both choices are fixed before every
analytic input. No integral is canceled, and the whole original Q stays. -/
theorem exists_original_eq_mixed_selected_angular
    (chain : Prefix tree)
    (mask : ActualSelectedFreeSpineAngular.Mask (remainderSpine chain))
    (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ prefixChoices : Choices chain,
      ∃ selectedChoices : ActualSelectedFreeSpineAngular.Choices mask,
        ∃ orientations : ActualSelectedFreeSpineAngular.Orientations mask,
        ActualSelectedFreeSpineAngular.IncomingWitness mask selectedChoices orientations ∧
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
          Measurable Q →
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
            (∫⁻ state, Q state
              ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
            ∫⁻ thetaPrefix, ∫⁻ thetaO,
              selectedRemainderPairing chain mask prefixChoices selectedChoices
                full d epsilon thetaPrefix thetaO Q
              ∂ActualSelectedFreeSpineAngular.selectedAngleMeasure mask d
              ∂prefixAngularMeasure chain d := by
  obtain ⟨prefixChoices, prefixLaw⟩ :=
    exists_lintegral_original_eq_native_angular chain full schedule presentations
  obtain ⟨selectedChoices, orientations, incoming, selectedLaw⟩ :=
    ActualSelectedSpineIncomingNormalization.exists_original_eq_normalized_selected_angular_with_incoming
      mask (remainderFull chain full)
      (remainderWellFormed chain).parentAcyclic.definition73AtomLinearization
      (remainderWellFormed chain).definition73AtomBranchPresentationFamily
  refine ⟨prefixChoices, selectedChoices, orientations, incoming, ?_⟩
  intro d hd epsilon he Q hQ
  rw [prefixLaw d hd epsilon he Q hQ, ← mul_assoc,
    ofReal_original_mul_prefix_surfaceScalar chain d he,
    nativeAngularPairing_eq_angularPairing]
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d
      (remainderData chain).incidence epsilon) *
      (∫⁻ thetaPrefix, ∫⁻ state,
        fluxProduct chain d full prefixChoices epsilon state thetaPrefix *
          Q (restorePrefix chain d full prefixChoices epsilon state thetaPrefix)
        ∂remainingSource chain d epsilon ∂prefixAngularMeasure chain d) = _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro thetaPrefix
  have hTest := (measurable_prefixTest chain prefixChoices full d epsilon hQ).comp
    (f := fun state : Definition73AllEdgeRealAssociatedVariables d
      (remainderData chain).incidence => (thetaPrefix, state))
    (measurable_const.prodMk measurable_id)
  exact selectedLaw d hd epsilon he
    (fun state => fluxProduct chain d full prefixChoices epsilon state thetaPrefix *
      Q (restorePrefix chain d full prefixChoices epsilon state thetaPrefix)) hTest

/-- The SAME literal full input, measurable event, real-time zero extension
and original associated functional now feed this actual mixed/selected word.
The full-state chart and Q-measurability are derived, not extra premises. -/
theorem exists_literal_indicator_eq_mixed_selected_angular
    (chain : Prefix tree)
    (mask : ActualSelectedFreeSpineAngular.Mask (remainderSpine chain))
    (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ prefixChoices : Choices chain,
      ∃ selectedChoices : ActualSelectedFreeSpineAngular.Choices mask,
        ∃ orientations : ActualSelectedFreeSpineAngular.Orientations mask,
        ActualSelectedFreeSpineAngular.IncomingWitness mask selectedChoices orientations ∧
        ∀ (d : ℕ), 0 < d →
          ∀ (lowest : 1 ≤ data.layers.bounds.ellLo)
            (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
            (fA : ApproximateOneParticleDensity d) (epsilon : ℝ), 0 < epsilon →
            ∀ (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
              (event : Set (Definition73RealAssociatedVariables d data.incidence)),
              MeasurableSet event →
              let originalQ := event.indicator (fun input => ENNReal.ofReal
                (definition73RealTimeZeroExtension
                  (definition73FullLiteralEquation78Input
                    full lowest labels tau fA initialLinks) input))
              let allEdgeQ := fun state :
                  Definition73AllEdgeRealAssociatedVariables d data.incidence =>
                originalQ
                  ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm state)
              schedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
                  presentations epsilon originalQ =
                ∫⁻ thetaPrefix, ∫⁻ thetaO,
                  selectedRemainderPairing chain mask prefixChoices selectedChoices
                    full d epsilon thetaPrefix thetaO allEdgeQ
                  ∂ActualSelectedFreeSpineAngular.selectedAngleMeasure mask d
                  ∂prefixAngularMeasure chain d := by
  obtain ⟨prefixChoices, selectedChoices, orientations, incoming, sourceLaw⟩ :=
    exists_original_eq_mixed_selected_angular chain mask full schedule presentations
  refine ⟨prefixChoices, selectedChoices, orientations, incoming, ?_⟩
  intro d hd lowest labels tau fA epsilon he initialLinks event hevent originalQ allEdgeQ
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  have originalMeasurable : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          full lowest labels tau fA initialLinks))).indicator hevent
  have allEdgeMeasurable : Measurable allEdgeQ := originalMeasurable.comp chart.symm.measurable
  have sourcePairing :
      (∫⁻ input, originalQ input
        ∂schedule.definition73FullRegularAssociatedMeasure full
          wf.linePathWellFormed presentations epsilon) =
      ∫⁻ state, allEdgeQ state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge full
      wf.linePathWellFormed presentations epsilon,
      lintegral_map allEdgeMeasurable chart.measurable]
    apply lintegral_congr
    intro input
    exact congrArg originalQ (chart.symm_apply_apply input).symm
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
    (∫⁻ input, originalQ input
      ∂schedule.definition73FullRegularAssociatedMeasure full
        wf.linePathWellFormed presentations epsilon) = _
  rw [sourcePairing]
  exact sourceLaw d hd epsilon he allEdgeQ allEdgeMeasurable

end

end Boltzmann.Molecule.ActualMixedPrefixSelectedRemainder
