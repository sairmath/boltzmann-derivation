module

public import Boltzmann.Estimates.Section92ActualCoveredWordGaussianAmplitude
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordAlgebra

/-!
# The actual restored word's weighted Covered Gaussian

The original cell and the SAME parameterProjection theta graph restrict
the literal weighted Covered PLUS source before its actual deletion-prefix
restoration. On the restoration's contact support, the published indicator
formula evaluates this test at the actual prefixContactExpansion. Its
complete stateTransport readback is the supplied target state.

The published source amplitude therefore retains its single initial gain,
original lineCount and original-end Gaussian reserve, while its complete
signed terminal Gaussian is read at this SAME target state, including
empty components. The weighted PrefixJoint consumer uses this pointwise
bound in the canonical primitive (9.78); no integral or rate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredRestoredWordGaussian

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Reorder
open MixedFixedRootComposition.Reorder.Word ActualProfileCutTree
open ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualODeletionContactReconstruction ActualODeletionPrefixClockBlock
open Section92ActualCoveredWordGaussianAmplitude
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family}

/-- The literal cell and same-theta graph test, restored through the actual
prefix and schedule, has the original-end reserve and complete terminal
Gaussian at THIS target state. All measurability and readback are proved. -/
theorem restored_coveredWeightedPlusPayload_le_gaussian
    (input : QualifiedSourceInput source family d p.epsilon)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    {constants : Constants} (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) :
    let trace := output.word.trace leaf.1
    let tree := (wordSpine output leaf no33B).1
    let target := output.word.target leaf.1
    let original := prefixContactExpansion trace input.presentations p.epsilon state
    let fixed := definition73RestrictFixedPhase d target.incidence state.1
    let star := (definition73RestrictStarPhase d target.incidence state.1, state.2)
    restoredObservable trace schedule input.presentations p.epsilon
      ((allEdgeCell output leaf).indicator (fun raw =>
        if (parameterProjection (wordSpine output leaf no33B).2 d theta, raw) ∈
            wordReadbackGraph output leaf no33B choices orientations input.presentations then
          coveredWeightedPlusPayload p hd two f0 finite input beta raw else 0)) state ≤
      ENNReal.ofReal (source.gain.factor d p.epsilon *
        (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
        ENNReal.ofReal (Real.exp (-(beta / 20) *
          ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(original.1 edge).2‖ ^ 2)) *
        ∏ terminal : TerminalComponent tree,
          ENNReal.ofReal (Real.exp (-(beta / 10) *
            ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
              ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2) -
              ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
                ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2))) := by
  intro trace tree target original fixed star
  let test := (allEdgeCell output leaf).indicator (fun raw =>
    if (parameterProjection (wordSpine output leaf no33B).2 d theta, raw) ∈
        wordReadbackGraph output leaf no33B choices orientations input.presentations then
      coveredWeightedPlusPayload p hd two f0 finite input beta raw else 0)
  have graphMeasurable : MeasurableSet
      {raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        (parameterProjection (wordSpine output leaf no33B).2 d theta, raw) ∈
          wordReadbackGraph output leaf no33B choices orientations input.presentations} :=
    (measurableSet_wordReadbackGraph output leaf no33B choices orientations
      input.presentations).preimage (measurable_const.prodMk measurable_id)
  have testMeasurable : Measurable test :=
    (Measurable.ite graphMeasurable
      (measurable_coveredWeightedPlusPayload p hd two f0 finite input beta q ell before highest)
      measurable_const).indicator (measurableSet_allEdgeCell output leaf)
  change restoredObservable trace schedule input.presentations p.epsilon test state ≤ _
  rw [restoredObservable_eq_indicator trace schedule input.presentations p.epsilon
    test testMeasurable]
  by_cases supported : state ∈ prefixContactSupport trace input.presentations p.epsilon
  · rw [Set.indicator_of_mem supported]
    change test original ≤ _
    dsimp only [test]
    by_cases inCell : original ∈ allEdgeCell output leaf
    · rw [Set.indicator_of_mem inCell]
      have transport : trace.stateTransport original = state :=
        stateTransport_prefixContactExpansion trace input.presentations p.epsilon state
      have bound := coveredWeightedPlusPayload_graph_le_gaussian
        p hd two f0 finite input tau_same beta betaPositive q ell before highest
          T horizon Bq BqNonnegative solutionBound output leaf no33B choices orientations theta
            original
      let left : ℝ≥0∞ :=
        if (parameterProjection (wordSpine output leaf no33B).2 d theta, original) ∈
            wordReadbackGraph output leaf no33B choices orientations input.presentations then
          coveredWeightedPlusPayload p hd two f0 finite input beta original else 0
      let right : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞ :=
        fun current =>
          ENNReal.ofReal (source.gain.factor d p.epsilon *
            (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
            ENNReal.ofReal (Real.exp (-(beta / 20) *
              ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(original.1 edge).2‖ ^ 2)) *
            ∏ terminal : TerminalComponent tree,
              ENNReal.ofReal (Real.exp (-(beta / 10) *
                ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
                  ‖((terminalState tree d
                    (definition73RestrictFixedPhase d target.incidence current.1)
                    (definition73RestrictStarPhase d target.incidence current.1, current.2)
                    terminal).1 edge).2‖ ^ 2) -
                  ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
                    ‖((terminalState tree d
                      (definition73RestrictFixedPhase d target.incidence current.1)
                      (definition73RestrictStarPhase d target.incidence current.1, current.2)
                      terminal).1 edge).2‖ ^ 2)))
      have cached : left ≤ right (trace.stateTransport original) := by
        with_reducible exact bound
      have readRight : right (trace.stateTransport original) = right state :=
        congrArg right transport
      with_reducible exact (Eq.mp
        (congrArg (fun value : ℝ≥0∞ => left ≤ value) readRight) cached)
    · rw [Set.indicator_of_notMem inCell]
      exact bot_le
  · rw [Set.indicator_of_notMem supported]
    exact bot_le

/-- The literal weighted restored test's nonzero value supplies the ORIGINAL
qualified support, leaf cell and SAME theta graph at the actual expansion.
The complete transport reads back THIS state. The canonical three-event
consumer uses these facts without a support or alignment premise. -/
theorem restored_coveredWeightedPlusPayload_nonzero_readback
    (input : QualifiedSourceInput source family d p.epsilon)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    {constants : Constants} (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) :
    let trace := output.word.trace leaf.1
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full
    let original := prefixContactExpansion trace input.presentations p.epsilon state
    restoredObservable trace schedule input.presentations p.epsilon
      ((allEdgeCell output leaf).indicator (fun raw =>
        if (parameterProjection (wordSpine output leaf no33B).2 d theta, raw) ∈
            wordReadbackGraph output leaf no33B choices orientations input.presentations then
          coveredWeightedPlusPayload p hd two f0 finite input beta raw else 0)) state ≠ 0 →
    (chart.symm original ∈ input.support ∩ originalCell input output.word leaf) ∧
    ((parameterProjection (wordSpine output leaf no33B).2 d theta, original) ∈
      wordReadbackGraph output leaf no33B choices orientations input.presentations) ∧
    trace.stateTransport original = state := by
  intro trace chart original nonzero
  let test := (allEdgeCell output leaf).indicator (fun raw =>
    if (parameterProjection (wordSpine output leaf no33B).2 d theta, raw) ∈
        wordReadbackGraph output leaf no33B choices orientations input.presentations then
      coveredWeightedPlusPayload p hd two f0 finite input beta raw else 0)
  have graphMeasurable : MeasurableSet
      {raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        (parameterProjection (wordSpine output leaf no33B).2 d theta, raw) ∈
          wordReadbackGraph output leaf no33B choices orientations input.presentations} :=
    (measurableSet_wordReadbackGraph output leaf no33B choices orientations
      input.presentations).preimage (measurable_const.prodMk measurable_id)
  have testMeasurable : Measurable test :=
    (Measurable.ite graphMeasurable
      (measurable_coveredWeightedPlusPayload p hd two f0 finite input beta q ell before highest)
      measurable_const).indicator (measurableSet_allEdgeCell output leaf)
  change restoredObservable trace schedule input.presentations p.epsilon test state ≠ 0 at nonzero
  rw [restoredObservable_eq_indicator trace schedule input.presentations p.epsilon
    test testMeasurable] at nonzero
  have inPrefix : state ∈ prefixContactSupport trace input.presentations p.epsilon := by
    by_contra outside
    exact nonzero (Set.indicator_of_notMem outside _)
  rw [Set.indicator_of_mem inPrefix] at nonzero
  change (allEdgeCell output leaf).indicator (fun raw =>
    if (parameterProjection (wordSpine output leaf no33B).2 d theta, raw) ∈
        wordReadbackGraph output leaf no33B choices orientations input.presentations then
      coveredWeightedPlusPayload p hd two f0 finite input beta raw else 0) original ≠ 0 at nonzero
  have inCell : original ∈ allEdgeCell output leaf := by
    by_contra outside
    exact nonzero (Set.indicator_of_notMem outside _)
  rw [Set.indicator_of_mem inCell] at nonzero
  have inGraph : (parameterProjection (wordSpine output leaf no33B).2 d theta, original) ∈
      wordReadbackGraph output leaf no33B choices orientations input.presentations := by
    by_contra outside
    exact nonzero (ite_eq_right outside)
  rw [ite_eq_left inGraph] at nonzero
  have supported : chart.symm original ∈ input.support := by
    by_contra outside
    have notPreimage : original ∉ chart.symm ⁻¹' input.support := outside
    apply nonzero
    unfold coveredWeightedPlusPayload Section92ActualCoveredOriginalPlusSource.coveredPlusPayload
    rw [Set.indicator_of_notMem notPreimage, zero_mul]
  exact ⟨⟨supported, inCell⟩, inGraph,
    stateTransport_prefixContactExpansion trace input.presentations p.epsilon state⟩

end
end Boltzmann.Estimates.Section92ActualCoveredRestoredWordGaussian
