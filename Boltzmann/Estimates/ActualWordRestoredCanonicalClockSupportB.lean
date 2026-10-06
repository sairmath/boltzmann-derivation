module

public import Boltzmann.Estimates.Section92ActualWordComponentFrameB
public import Boltzmann.Molecule.MixedFixedRootCompositionReorderRestoration
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# Original physical clock support in the actual restored extended word frame

`ActualWordRestoredCanonicalClockSupport`, for words whose leaves may carry
`{33B}` components: the restored test, the original cell, the original
source support and the strict physical clock domain are the same objects as
in the original module (none of them reads the co-spine); only the computed
actual component frame is the extended one
(`Section92ActualWordComponentFrameB`). Nonzero restoration supplies
original regular contact and the strict physical clock domain, before those
facts are read on the same target and its computed actual extended
component frame.

Consumer: the prescribed C primitive's clock support in (9.78) on the
extended co-spine. This gives no source integral identity or AE density
replacement for a new payload; no `NoThirtyThreeB` is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualWordRestoredCanonicalClockSupportB

open Classical MeasureTheory Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open ActualODeletionContactReconstruction ActualODeletionPrefixClockBlock
open Section92ActualWordComponentFrameB
open scoped ENNReal

noncomputable section

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- A measurable payload inside the literal original support and leaf cell
has the original strict clock windows and genuine regular contact on the
same restored target and actual extended frame. No support or window is
assumed. -/
theorem restored_masked_payload_actual_clock_supportB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (i : ℕ)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (payload : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) :
    let trace := output.word.trace leaf.1
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full
    let test := (allEdgeCellCore output leaf).indicator
      ((chart.symm ⁻¹' input.support).indicator payload)
    Measurable test →
    restoredObservable trace schedule input.presentations epsilon test state ≠ 0 →
    (∀ atom, state ∈
      (ActualNativeFreeSpine.canonicalFamily trace.target_wellFormed atom).definition73RegularContactStateSet epsilon) ∧
    (∀ atom, state.2 atom ∈ Set.Ioo
      ((((source.molecule.data.layers.atomLayer (trace.retainedAtomEmbedding atom)).val : ℝ) - 1) *
        (input.tau.1 : ℝ))
      (((source.molecule.data.layers.atomLayer (trace.retainedAtomEmbedding atom)).val : ℝ) *
        (input.tau.1 : ℝ))) ∧
    (∀ atom, state.2 atom ∈ Set.Ioo
      (((((output.word.target leaf.1).layers.atomLayer atom).val : ℝ) - 1) * (input.tau.1 : ℝ))
      ((((output.word.target leaf.1).layers.atomLayer atom).val : ℝ) * (input.tau.1 : ℝ))) ∧
    let R := actualComponentFreeRemainderB output leaf select noTwo i
    let read := actualComponentStateB output leaf select noTwo i d state
    (∀ atom, read ∈
      (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) ∧
    (∀ atom, read.2 atom = state.2 (R.atom atom)) ∧
    (∀ atom, read.2 atom ∈ Set.Ioo
      ((((source.molecule.data.layers.atomLayer
        (trace.retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) * (input.tau.1 : ℝ))
      (((source.molecule.data.layers.atomLayer
        (trace.retainedAtomEmbedding (R.atom atom))).val : ℝ) * (input.tau.1 : ℝ))) := by
  intro trace chart test measurableTest nonzero
  rw [restoredObservable_eq_indicator trace schedule input.presentations epsilon test measurableTest]
    at nonzero
  have inPrefix : state ∈ prefixContactSupport trace input.presentations epsilon := by
    by_contra outside
    exact nonzero (Set.indicator_of_notMem outside _)
  rw [Set.indicator_of_mem inPrefix] at nonzero
  let original := prefixContactExpansion trace input.presentations epsilon state
  let z := chart.symm original
  change (allEdgeCellCore output leaf).indicator
    ((chart.symm ⁻¹' input.support).indicator payload) original ≠ 0 at nonzero
  have inCell : original ∈ allEdgeCellCore output leaf := by
    by_contra outside
    exact nonzero (Set.indicator_of_notMem outside _)
  rw [Set.indicator_of_mem inCell] at nonzero
  have supported : z ∈ input.support := by
    by_contra outside
    have notPreimage : original ∉ chart.symm ⁻¹' input.support := outside
    exact nonzero (Set.indicator_of_notMem notPreimage payload)
  have originalDomain : z.2 ∈ definition73RealAssociatedTimeDomain
      source.molecule.data.layers input.tau := by
    by_contra outside
    apply supported.1
    unfold QualifiedSourceInput.originalPlusQ
    rw [ite_eq_right outside, mul_zero]
  have chartRead : chart z = original := chart.apply_symm_apply original
  have originalRegular : ∀ atom, original ∈
      (input.presentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    have contact := supported.2 atom
    change chart z ∈ _ at contact
    rwa [chartRead] at contact
  have transport : trace.stateTransport original = state :=
    stateTransport_prefixContactExpansion trace input.presentations epsilon state
  have targetRegular : ∀ atom, state ∈
      (ActualNativeFreeSpine.canonicalFamily trace.target_wellFormed atom).definition73RegularContactStateSet epsilon := by
    have regular := regular_stateTransport trace input.presentations
      (ActualNativeFreeSpine.canonicalFamily trace.target_wellFormed) epsilon original originalRegular
    simpa only [transport] using regular
  have targetClock : ∀ atom, state.2 atom = original.2 (trace.retainedAtomEmbedding atom) := by
    intro atom
    rw [← transport]
    exact stateTransport_clock trace original atom
  have targetWindow : ∀ atom, state.2 atom ∈ Set.Ioo
      ((((source.molecule.data.layers.atomLayer (trace.retainedAtomEmbedding atom)).val : ℝ) - 1) *
        (input.tau.1 : ℝ))
      (((source.molecule.data.layers.atomLayer (trace.retainedAtomEmbedding atom)).val : ℝ) *
        (input.tau.1 : ℝ)) := by
    intro atom
    rw [targetClock atom]
    exact originalDomain.1 (trace.retainedAtomEmbedding atom)
  obtain ⟨bounds, layerRead⟩ := trace.atomLayer_retainedAtomEmbedding
  have layerValue : ∀ atom, ((output.word.target leaf.1).layers.atomLayer atom).val =
      (source.molecule.data.layers.atomLayer (trace.retainedAtomEmbedding atom)).val := by
    intro atom
    have read := congrArg Subtype.val (layerRead atom)
    simpa only [AtomLayer.val_cast] using read
  have frameFacts := actual_component_frame_source_readbackB output leaf select noTwo i d state
    targetRegular
  refine ⟨targetRegular, targetWindow, ?_, frameFacts.1, frameFacts.2.2, ?_⟩
  · intro atom
    simpa only [layerValue atom] using targetWindow atom
  · intro atom
    rw [frameFacts.2.2 atom]
    exact targetWindow _

end
end Boltzmann.Estimates.ActualWordRestoredCanonicalClockSupportB
