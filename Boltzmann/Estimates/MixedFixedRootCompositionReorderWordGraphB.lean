module

public import Boltzmann.Molecule.MixedFixedRootCompositionReorderObservationB
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordGraph
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBOutput
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# The (9.75) graph form of (9.66) for words whose leaves may carry `{33B}` components

Locked arXiv:2408.07818v3, (9.64)–(9.75) (printed pp. 87–89), Definitions
8.11 and 8.12 (pp. 70–72), Proposition 8.18 with (8.9) (p. 74), Definition
7.3(2) (p. 64), and Proposition 9.3(2) with its printed Case 3 and the lower
gaps (9.23) (pp. 78–82).

`wordReorderGraphB` is the second conjunct of `WordReorderStatement` (the
graph form consumed by the (9.75) assembly, proved without `{33B}` components
by `MixedFixedRootCompositionReorderWordGraph.wordReorder`) for EVERY produced
`Proposition97Qualified.Output`, on the extended refined co-spines
`outputCoSpineBCore output leaf (select leaf) noTwo` (every `{33B}` component of
a leaf's run output is one `thirtyThreeB` node), with ONE choice of geometry
per leaf, that of the extended observation law `exists_observationB`: the
normalized original integral of a measurable nonnegative `Q` is at most the
sum over the leaves of the integrals, normals outermost, then clocks, then
partner velocities, of the extended leaf pairing `wordPairingB` of the
ORIGINAL physical product of incoming cross sections at the selected source
atoms `sourceSelectedAtomsB` times `Q`, restricted to the extended source
parameter graph `wordReadbackGraphB`.

The proof is the proof of `wordReorder`. The original integral splits over
the leaves through each leaf's own deletion clock restoration and original
cell (`sourceIntegral_eq_sum_restoredCore`, which does not read the co-spine). On
each leaf, the observation law is applied on the leaf's target with the test
read back at the transported original states: there the target readers are
the source graph's readers and the extended cross-section product is the
original physical product (`selectedFluxB_stateTransport`). The only new step
is the (9.23) restriction factor `restrictionB` carried by the extended
observation law: it is invisible on the leaf's restored cell test
(`lintegral_mul_restrictionB_of_separated`), because the regular part of that
test is dominated by the restored cell test of `Q` itself, on which (9.23)
holds at every Case 3 leaf.

## Hypotheses added relative to `wordReorder`

`NoThirtyThreeB` is replaced by the two parameters of `outputCoSpineBCore`: a
per-leaf selection `select` and `noTwo` (the qualified sources'
`SourceQualification.noTwoOvSegments`). The analytic conditions are those of
the printed Case 3 and bind only at Case 3 `{33B}` leaves: the dimension-only
threshold `ε ≤ nonserialThreshold d`, and (9.23) on each leaf cell for the
restored cell test of `Q`, in the exact hypothesis form of
`output_eq_sum_coSpineB_of_thirtyThreeBCore` (`ThirtyThreeBSeparatedOnCellCore` for
`Q` read through the full real chart, with the whole event). The original
`Q`, the physical `ε`, the original schedule and presentations and the
original epsilon normalization are kept; no extra gain factor.

## Nonclaims

The (9.66) identity (the first conjunct of `WordReorderStatement`) is not
restated here. No producer of (9.23) on the leaf cell is given (its intended
producer is GAIN's LowerNoWeakExportCore through HUB's (9.23) dispatch), and no
estimate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.MixedFixedRootCompositionReorderWordGraphB

open Classical MeasureTheory Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB MixedFixedRootComposition.ReorderB
open ActualProfileCutTree ActualProfileCutTree.P818 ActualODeletionPrefixClockBlock
open ActualNativeFreeSpine ActualNormalThreeAngularChart
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818
open Section92ActualSelectedAtomsB Section92ActualWordReadbackB Section92ActualWordPairingB
open MixedFixedRootCompositionReorderWordB
open scoped ENNReal BigOperators

noncomputable section

/-! ## The selected angular charts of the extended co-spine -/

section Charts

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

-- copy of measurePreserving_angularCoordinatesB in Section92ActualCoveredWordOuterIntegralB
-- (not imported: that module lies downstream of the reorder law)
private theorem measurePreserving_angularCoordinatesB (spine : CoSpineB tree) (d : ℕ) :
    MeasurePreserving (angularCoordinatesB spine d) (selectedAngleMeasureB spine d)
      (Measure.pi (fun _ : Fin (selectedCountB spine) => angularMeasure d)) := by
  letI : SigmaFinite (angularMeasure d) := by
    unfold angularMeasure
    infer_instance
  induction spine with
  | leaf _ _ =>
      change MeasurePreserving
        (MeasurableEquiv.ofUniqueOfUnique PUnit (Fin 0 → AngularVariables d))
        (Measure.dirac PUnit.unit)
        (Measure.pi (fun _ : Fin 0 => angularMeasure d))
      refine ⟨MeasurableEquiv.measurable _, ?_⟩
      rw [Measure.map_dirac' (MeasurableEquiv.measurable _)]
      exact (Measure.pi_of_empty _ _).symm
  | kept _ _ _ next ih => exact ih
  | thirtyThreeB _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih =>
      exact ((measurePreserving_piFinSuccAbove
        (fun _ : Fin (selectedCountB next + 1) => angularMeasure d) 0).symm).comp
          ((MeasurePreserving.id (angularMeasure d)).prod ih)
  | collisionSelect _ _ _ _ _ next ih =>
      exact ((measurePreserving_piFinSuccAbove
        (fun _ : Fin (selectedCountB next + 1) => angularMeasure d) 0).symm).comp
          ((MeasurePreserving.id (angularMeasure d)).prod ih)

-- copy of measurePreserving_terminalCoordinatesB in Section92ActualCoveredWordOuterIntegralB
private theorem measurePreserving_terminalCoordinatesB (spine : CoSpineB tree) (d : ℕ) :
    MeasurePreserving (terminalCoordinatesB spine d) (selectedAngleMeasureB spine d)
      (Measure.pi (fun _ : ↥(selectedTerminalComponentsB spine) => angularMeasure d)) := by
  letI : SigmaFinite (angularMeasure d) := by
    unfold angularMeasure
    infer_instance
  exact (measurePreserving_piCongrLeft
    (fun _ : ↥(selectedTerminalComponentsB spine) => angularMeasure d)
    (selectedTerminalEquivB spine)).comp (measurePreserving_angularCoordinatesB spine d)

-- copy of lintegral_selectedAngleMeasure_eq_terminalB in
-- Section92ActualCoveredWordOuterIntegralB
private theorem lintegral_selectedAngleMeasure_eq_terminalB (spine : CoSpineB tree) (d : ℕ)
    (F : AnglesB spine d → ℝ≥0∞) :
    (∫⁻ theta, F theta ∂selectedAngleMeasureB spine d) =
      ∫⁻ named, F ((terminalCoordinatesB spine d).symm named)
        ∂Measure.pi (fun _ : ↥(selectedTerminalComponentsB spine) => angularMeasure d) :=
  (measurePreserving_terminalCoordinatesB spine d).symm.lintegral_map_equiv F

end Charts

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-! ## The cross-section product read on the source -/

/-- **The extended cross-section product at a transported state is the
original physical product** at the selected source atoms: for every original
state in regular contact (for any source presentation family), the recursive
product `selectedFluxB` of the leaf's extended co-spine, read at the state
transported by the leaf's deletion prefix, is the product over
`sourceSelectedAtomsB` of the original incoming cross sections. -/
theorem selectedFluxB_stateTransport (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (original : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (regular : ∀ atom,
      original ∈ (sourcePresentations atom).definition73RegularContactStateSet epsilon) :
    selectedFluxB (outputCoSpineBCore output leaf select noTwo).2 d epsilon
        ((output.word.trace leaf.1).stateTransport original) =
      ∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
        definition73IncomingFlux epsilon
          (original.2 atom, (sourcePresentations atom).incomingPhasePair original.1) := by
  let trace := output.word.trace leaf.1
  let twf := trace.target_wellFormed
  rw [fluxProductB (outputCoSpineBCore output leaf select noTwo).2 d epsilon (canonicalFamily twf)
    (trace.stateTransport original)
    (regular_stateTransport trace sourcePresentations (canonicalFamily twf) epsilon
      original regular)]
  simp only [sourceSelectedAtomsB, Finset.prod_map]
  exact Finset.prod_congr rfl fun atom _ =>
    incomingFlux_stateTransport trace sourcePresentations (canonicalFamily twf) epsilon
      original regular atom

/-! ## One leaf -/

/-- The extended observation law of a leaf's refined co-spine at the leaf's
actual target source, with the (9.23) restriction factor (the form
`exists_observationB` supplies). -/
private def LeafLawB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2) : Prop :=
  ∀ (W : ParametersB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence) → ℝ≥0∞),
    Measurable W →
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (output.word.target leaf.1).incidence
        epsilon) *
        (∫⁻ state, W (parameterReaderB (outputCoSpineBCore output leaf select noTwo).2 choices
            orientations (targetFullCore output leaf) d epsilon state,
            (selectedFluxB (outputCoSpineBCore output leaf select noTwo).2 d epsilon state, state)) *
            restrictionB (outputCoSpineBCore output leaf select noTwo).2 d epsilon state
          ∂actualSource (output.word.target leaf.1) (output.word.trace leaf.1).target_wellFormed
            d epsilon) =
      ∫⁻ theta, unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
          (targetFullCore output leaf) d epsilon theta
          (fun obs => obs.1 *
            W (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs))
        ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d

/-- The (9.75) graph form on one leaf of the extended word: the leaf's
restored target integral of the regular part of `Q` is at most the
selected-angle integral of the extended leaf pairing of the original physical
product times `Q` on the extended source graph, under (9.23) at the leaf's
Case 3 pairs wherever the restored cell test of `Q` does not vanish. -/
private theorem leaf_graph_leB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (law : LeafLawB output leaf select noTwo choices orientations)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (hQ : Measurable Q)
    (separated : ∀ state,
      (∀ atom, state ∈ (canonicalFamily (output.word.trace leaf.1).target_wellFormed
        atom).definition73RegularContactStateSet epsilon) →
      restoredObservable (output.word.trace leaf.1) sourceSchedule sourcePresentations epsilon
          ((allEdgeCellCore output leaf).indicator Q) state ≠ 0 →
      ∀ pair ∈ case3Pairs (outputCoSpineBCore output leaf select noTwo).2,
        SeparatedAt (output.word.target leaf.1).incidence d epsilon pair.1 pair.2 state) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (output.word.target leaf.1).incidence
        epsilon) *
        ∫⁻ state, restoredObservable (output.word.trace leaf.1) sourceSchedule
            sourcePresentations epsilon ((allEdgeCellCore output leaf).indicator
              ({original : Definition73AllEdgeRealAssociatedVariables d
                  source.molecule.data.incidence | ∀ atom, original ∈
                (sourcePresentations atom).definition73RegularContactStateSet epsilon}.indicator Q))
            state
          ∂actualSource (output.word.target leaf.1) (output.word.trace leaf.1).target_wellFormed
            d epsilon ≤
      ∫⁻ theta, wordPairingB output leaf select noTwo choices sourceSchedule sourcePresentations
          theta
          (fun obs => (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
              definition73IncomingFlux epsilon
                (obs.2.2 atom, (sourcePresentations atom).incomingPhasePair obs.2.1)) *
            if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
                wordReadbackGraphB output leaf select noTwo choices orientations
                  sourcePresentations
              then Q obs.2 else 0)
        ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d := by
  let trace := output.word.trace leaf.1
  let spine := (outputCoSpineBCore output leaf select noTwo).2
  let Reg : Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
    {original | ∀ atom, original ∈
      (sourcePresentations atom).definition73RegularContactStateSet epsilon}
  let product : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence →
      ℝ≥0∞ := fun original => ∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
    definition73IncomingFlux epsilon
      (original.2 atom, (sourcePresentations atom).incomingPhasePair original.1)
  have hproduct : Measurable product :=
    measurable_incomingFluxProduct (sourceSelectedAtomsB output leaf select noTwo)
      sourcePresentations epsilon
  let graph := wordReadbackGraphB output leaf select noTwo choices orientations
    sourcePresentations
  have hgraph : MeasurableSet graph :=
    measurableSet_wordReadbackGraphB output leaf select noTwo choices orientations
      sourcePresentations
  -- The source test of a parameter tuple and an accumulated cross section.
  let G : ParametersB spine d × ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
    fun point original => (if (point.1, original) ∈ graph then Q original else 0) *
      (if point.2 ≤ product original then 1 else 0)
  have hGjoint : Measurable (fun point : (ParametersB spine d × ℝ≥0∞) ×
      Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence =>
      G point.1 point.2) :=
    (Measurable.ite (hgraph.preimage (measurable_fst.fst.prodMk measurable_snd))
        (hQ.comp measurable_snd) measurable_const).mul
      (Measurable.ite (measurableSet_le measurable_fst.snd (hproduct.comp measurable_snd))
        measurable_const measurable_const)
  have hG (point : ParametersB spine d × ℝ≥0∞) : Measurable (G point) :=
    (Measurable.ite (hgraph.preimage (measurable_const.prodMk measurable_id)) hQ
        measurable_const).mul
      (Measurable.ite (measurableSet_le measurable_const hproduct) measurable_const
        measurable_const)
  have hcellG : Measurable (fun point : (ParametersB spine d × ℝ≥0∞) ×
      Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence =>
      (allEdgeCellCore output leaf).indicator (G point.1) point.2) := by
    simp only [Set.indicator_apply]
    exact Measurable.ite ((measurableSet_allEdgeCellCore output leaf).preimage measurable_snd)
      hGjoint measurable_const
  -- The target test.
  let W : ParametersB spine d × (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) → ℝ≥0∞ :=
    fun x => restoredObservable trace sourceSchedule sourcePresentations epsilon
      ((allEdgeCellCore output leaf).indicator (G (x.1, x.2.1))) x.2.2
  have hW : Measurable W := by
    have base := measurable_restoredObservable_parameter trace sourceSchedule
      sourcePresentations epsilon hcellG
    have rearrange : Measurable (fun x : ParametersB spine d × (ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) =>
        ((x.1, x.2.1), x.2.2)) :=
      (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
    exact Measurable.comp
      (g := fun input : (ParametersB spine d × ℝ≥0∞) ×
          Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence =>
        restoredObservable trace sourceSchedule sourcePresentations epsilon
          (fun original => (allEdgeCellCore output leaf).indicator (G input.1) original) input.2)
      (f := fun x : ParametersB spine d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) =>
        ((x.1, x.2.1), x.2.2))
      base rearrange
  have hReg : MeasurableSet Reg := by
    simp only [Reg, Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (sourcePresentations atom).measurableSet_definition73RegularContactStateSet epsilon
  -- (i) On every target state, the test read at the target readers is the
  -- regular part of `Q`.
  have fiber (state : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) :
      W (parameterReaderB spine choices orientations (targetFullCore output leaf) d epsilon state,
          (selectedFluxB spine d epsilon state, state)) =
        restoredObservable trace sourceSchedule sourcePresentations epsilon
          ((allEdgeCellCore output leaf).indicator (Reg.indicator Q)) state := by
    refine restoredObservable_congr_fiber trace sourceSchedule sourcePresentations epsilon
      ((hG _).indicator (measurableSet_allEdgeCellCore output leaf))
      ((hQ.indicator hReg).indicator (measurableSet_allEdgeCellCore output leaf)) state ?_
    intro original transported
    by_cases cell : original ∈ allEdgeCellCore output leaf
    · rw [Set.indicator_of_mem cell, Set.indicator_of_mem cell]
      by_cases regular : original ∈ Reg
      · rw [Set.indicator_of_mem regular]
        have inGraph : (parameterReaderB spine choices orientations (targetFullCore output leaf) d
            epsilon state, original) ∈ graph := ⟨regular, by rw [← transported]⟩
        have flux : selectedFluxB spine d epsilon state = product original := by
          rw [← transported]
          exact selectedFluxB_stateTransport output leaf select noTwo sourcePresentations
            original regular
        simp only [G, ite_eq_left inGraph, flux, le_refl, ite_true, mul_one]
      · rw [Set.indicator_of_notMem regular]
        have notGraph : (parameterReaderB spine choices orientations (targetFullCore output leaf) d
            epsilon state, original) ∉ graph := fun member => regular member.1
        simp only [G, ite_eq_right notGraph, zero_mul]
    · rw [Set.indicator_of_notMem cell, Set.indicator_of_notMem cell]
  -- (ii) The accumulated cross section is dominated by the physical product.
  have bound (theta : AnglesB spine d)
      (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence) :
      obs.1 * W (parameterProjectionB spine d theta, obs) ≤
        restoredObservable trace sourceSchedule sourcePresentations epsilon
          ((allEdgeCellCore output leaf).indicator (fun original => product original *
            if (parameterProjectionB spine d theta, original) ∈ graph then Q original else 0))
          obs.2 := by
    have hcell : Measurable ((allEdgeCellCore output leaf).indicator
        (G (parameterProjectionB spine d theta, obs.1))) :=
      (hG _).indicator (measurableSet_allEdgeCellCore output leaf)
    have hright : Measurable ((allEdgeCellCore output leaf).indicator (fun original =>
        product original *
          if (parameterProjectionB spine d theta, original) ∈ graph then Q original else 0)) :=
      (hproduct.mul (Measurable.ite (hgraph.preimage (measurable_const.prodMk measurable_id))
        hQ measurable_const)).indicator (measurableSet_allEdgeCellCore output leaf)
    have scaled := congrFun (restoredObservable_const_mul trace sourceSchedule
      sourcePresentations epsilon obs.1 _ hcell) obs.2
    have hscaled : Measurable (fun original => obs.1 * (allEdgeCellCore output leaf).indicator
        (G (parameterProjectionB spine d theta, obs.1)) original) :=
      measurable_const.mul hcell
    refine scaled.symm.le.trans ?_
    refine restoredObservable_mono trace sourceSchedule sourcePresentations epsilon
      hscaled hright (fun original => ?_) obs.2
    dsimp only
    by_cases cell : original ∈ allEdgeCellCore output leaf
    · rw [Set.indicator_of_mem cell, Set.indicator_of_mem cell]
      simp only [G]
      by_cases le : obs.1 ≤ product original
      · rw [ite_eq_left le, mul_one]
        exact mul_le_mul' le le_rfl
      · rw [ite_eq_right le, mul_zero, mul_zero]
        exact zero_le
    · rw [Set.indicator_of_notMem cell, Set.indicator_of_notMem cell, mul_zero]
  -- (iii) The (9.23) restriction factor is invisible on the regular part of
  -- the restored cell test.
  have hRegCell : Measurable ((allEdgeCellCore output leaf).indicator (Reg.indicator Q)) :=
    (hQ.indicator hReg).indicator (measurableSet_allEdgeCellCore output leaf)
  have hCell : Measurable ((allEdgeCellCore output leaf).indicator Q) :=
    hQ.indicator (measurableSet_allEdgeCellCore output leaf)
  have dominated : (allEdgeCellCore output leaf).indicator (Reg.indicator Q) ≤
      (allEdgeCellCore output leaf).indicator Q := by
    intro original
    by_cases cell : original ∈ allEdgeCellCore output leaf
    · rw [Set.indicator_of_mem cell, Set.indicator_of_mem cell]
      exact Set.indicator_le_self Reg Q original
    · rw [Set.indicator_of_notMem cell, Set.indicator_of_notMem cell]
  have invisible := lintegral_mul_restrictionB_of_separated spine (targetFullCore output leaf) d
    epsilon (restoredObservable trace sourceSchedule sourcePresentations epsilon
      ((allEdgeCellCore output leaf).indicator (Reg.indicator Q)))
    (fun state regular nonzero => separated state regular fun zero => nonzero
      (le_antisymm ((restoredObservable_mono trace sourceSchedule sourcePresentations epsilon
        hRegCell hCell dominated state).trans_eq zero) zero_le))
  calc ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (output.word.target leaf.1).incidence epsilon) *
        ∫⁻ state, restoredObservable trace sourceSchedule sourcePresentations epsilon
            ((allEdgeCellCore output leaf).indicator (Reg.indicator Q)) state
          ∂actualSource (output.word.target leaf.1) (output.word.trace leaf.1).target_wellFormed
            d epsilon =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (output.word.target leaf.1).incidence epsilon) *
        ∫⁻ state, restoredObservable trace sourceSchedule sourcePresentations epsilon
            ((allEdgeCellCore output leaf).indicator (Reg.indicator Q)) state *
            restrictionB spine d epsilon state
          ∂actualSource (output.word.target leaf.1) (output.word.trace leaf.1).target_wellFormed
            d epsilon := by
        congr 1
        exact invisible.symm
    _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (output.word.target leaf.1).incidence epsilon) *
        ∫⁻ state, W (parameterReaderB spine choices orientations (targetFullCore output leaf) d
            epsilon state, (selectedFluxB spine d epsilon state, state)) *
            restrictionB spine d epsilon state
          ∂actualSource (output.word.target leaf.1) (output.word.trace leaf.1).target_wellFormed
            d epsilon := by
        congr 1
        exact lintegral_congr fun state => by rw [fiber state]
    _ = ∫⁻ theta, unweightedB spine choices (targetFullCore output leaf) d epsilon theta
          (fun obs => obs.1 * W (parameterProjectionB spine d theta, obs))
        ∂selectedAngleMeasureB spine d := law W hW
    _ ≤ ∫⁻ theta, unweightedB spine choices (targetFullCore output leaf) d epsilon theta
          (fun obs => restoredObservable trace sourceSchedule sourcePresentations epsilon
            ((allEdgeCellCore output leaf).indicator (fun original => product original *
              if (parameterProjectionB spine d theta, original) ∈ graph then Q original else 0))
            obs.2)
        ∂selectedAngleMeasureB spine d :=
        lintegral_mono fun theta => unweighted_monoB spine d epsilon (targetFullCore output leaf)
          choices theta _ _ (bound theta)
    _ = _ := rfl

/-! ## The word -/

/-- **The (9.75) graph form of (9.66) for an actual qualified word whose leaves
may carry `{33B}` components, with ONE choice of geometry per leaf.** For
every produced output, per-leaf selection and `noTwo`, at every positive
epsilon below the dimension-only Case 3 threshold, geometric choices exist for
every leaf before the schedule, presentations and test such that, for EVERY
measurable nonnegative `Q` with (9.23) on the leaf cells
(`ThirtyThreeBSeparatedOnCellCore`, the hypothesis of
`output_eq_sum_coSpineB_of_thirtyThreeBCore`), the normalized original integral of
`Q` is at most the sum over the leaves of the extended leaf pairings of the
original physical product at the selected source atoms times `Q` on the
extended source parameter graph, the selected normals outermost, then the
selected clocks, then the partners. -/
theorem wordReorderGraphB (output : PerLeafCore constants input)
    (select : Leaf output.word → ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (hepsilon : 0 < epsilon) (small : epsilon ≤ nonserialThreshold d) :
    ∃ (choices : ∀ leaf : Leaf output.word,
        ChoicesB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
      (orientations : ∀ leaf : Leaf output.word,
        OrientationsB (outputCoSpineBCore output leaf (select leaf) noTwo).2),
      (∀ leaf, IncomingWitnessB (outputCoSpineBCore output leaf (select leaf) noTwo).2
        (choices leaf) (orientations leaf)) ∧
      ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (sourcePresentations :
          source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
        (Q : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞),
        Measurable Q →
        ThirtyThreeBSeparatedOnCellCore output sourceSchedule sourcePresentations
          (fun real => Q (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
            input.full real)) Set.univ →
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
            epsilon) *
            (∫⁻ state, Q state
              ∂sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations
                epsilon) ≤
          ∑ leaf : Leaf output.word,
            ∫⁻ omega, ∫⁻ time, ∫⁻ velocity,
              wordPairingB output leaf (select leaf) noTwo (choices leaf) sourceSchedule
                sourcePresentations
                ((terminalCoordinatesB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d).symm
                  (fun terminal => (time terminal, (omega terminal, velocity terminal))))
                (fun obs => (∏ atom ∈ sourceSelectedAtomsB output leaf (select leaf) noTwo,
                    definition73IncomingFlux epsilon
                      (obs.2.2 atom, (sourcePresentations atom).incomingPhasePair obs.2.1)) *
                  if (parameterProjectionB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d
                      ((terminalCoordinatesB (outputCoSpineBCore output leaf (select leaf) noTwo).2
                        d).symm
                        (fun terminal => (time terminal, (omega terminal, velocity terminal)))),
                      obs.2) ∈
                    wordReadbackGraphB output leaf (select leaf) noTwo (choices leaf)
                      (orientations leaf) sourcePresentations
                  then Q obs.2 else 0)
              ∂Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
                (volume : Measure (Velocity d)))
              ∂Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
                (volume : Measure ℝ))
              ∂Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
                HardSphere.collisionSphereMeasure d) := by
  have hd : 2 ≤ d := input.dimension
  have each := fun leaf : Leaf output.word =>
    exists_observationB (outputCoSpineBCore output leaf (select leaf) noTwo).2
      (targetFullCore output leaf)
  choose choices orientations witness law using each
  refine ⟨choices, orientations, witness, ?_⟩
  intro sourceSchedule sourcePresentations Q hQ separatedOnCell
  have leafLaw (leaf : Leaf output.word) :
      LeafLawB output leaf (select leaf) noTwo (choices leaf) (orientations leaf) :=
    fun W hW => law leaf d hd epsilon hepsilon (smallB_of_le_threshold _ small)
      (canonicalSchedule (output.word.trace leaf.1).target_wellFormed)
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed) W hW
  let Reg : Set (Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence) :=
    {original | ∀ atom, original ∈
      (sourcePresentations atom).definition73RegularContactStateSet epsilon}
  have hReg : MeasurableSet Reg := by
    simp only [Reg, Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (sourcePresentations atom).measurableSet_definition73RegularContactStateSet epsilon
  have regular : (∫⁻ state, Q state
        ∂sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon) =
      ∫⁻ state, Reg.indicator Q state
        ∂sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon := by
    apply lintegral_congr_ae
    filter_upwards [sourceSchedule.ae_definition73ScheduledRegularJointMeasure_contact (d := d)
      source.molecule.wellFormed.linePathWellFormed sourcePresentations epsilon]
      with state member
    exact (Set.indicator_of_mem (s := Reg) member Q).symm
  rw [regular, sourceIntegral_eq_sum_restoredCore output hepsilon sourceSchedule
    sourcePresentations _ (hQ.indicator hReg)]
  refine Finset.sum_le_sum fun leaf _ => ?_
  -- (9.23) on the leaf cell, read on the restored cell test.
  have separated : ∀ state,
      (∀ atom, state ∈ (canonicalFamily (output.word.trace leaf.1).target_wellFormed
        atom).definition73RegularContactStateSet epsilon) →
      restoredObservable (output.word.trace leaf.1) sourceSchedule sourcePresentations epsilon
          ((allEdgeCellCore output leaf).indicator Q) state ≠ 0 →
      ∀ pair ∈ case3Pairs (outputCoSpineBCore output leaf (select leaf) noTwo).2,
        SeparatedAt (output.word.target leaf.1).incidence d epsilon pair.1 pair.2 state := by
    intro state hregular nonzero pair member
    have test := leafTest_eqCore output leaf sourceSchedule sourcePresentations Q hQ 1 state
    simp only [one_mul] at test
    obtain ⟨X, hX, hB, atoms⟩ :=
      case3Pairs_outputCoSpineBCore output leaf (select leaf) noTwo pair member
    exact separatedOnCell leaf.1 leaf.2 state hregular
      (fun zero => nonzero (test.symm.trans zero)) X hX hB pair.1 pair.2 atoms
  refine (leaf_graph_leB output leaf (select leaf) noTwo (choices leaf) (orientations leaf)
    (leafLaw leaf) sourceSchedule sourcePresentations Q hQ separated).trans (le_of_eq ?_)
  let spine := (outputCoSpineBCore output leaf (select leaf) noTwo).2
  let graph := wordReadbackGraphB output leaf (select leaf) noTwo (choices leaf)
    (orientations leaf) sourcePresentations
  have hH : Measurable (fun point : AnglesB spine d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        source.molecule.data.incidence) =>
      (∏ atom ∈ sourceSelectedAtomsB output leaf (select leaf) noTwo,
        definition73IncomingFlux epsilon
          (point.2.2.2 atom, (sourcePresentations atom).incomingPhasePair point.2.2.1)) *
        if (parameterProjectionB spine d point.1, point.2.2) ∈ graph then Q point.2.2 else 0) :=
    ((measurable_incomingFluxProduct (sourceSelectedAtomsB output leaf (select leaf) noTwo)
        sourcePresentations epsilon).comp measurable_snd.snd).mul
      (Measurable.ite ((measurableSet_wordReadbackGraphB output leaf (select leaf) noTwo
          (choices leaf) (orientations leaf) sourcePresentations).preimage
          (((measurable_parameterProjectionB spine d).comp measurable_fst).prodMk
            measurable_snd.snd))
        (hQ.comp measurable_snd.snd) measurable_const)
  have hF := (measurable_wordPairingB output leaf (select leaf) noTwo (choices leaf)
    sourceSchedule sourcePresentations hH).comp (terminalCoordinatesB spine d).symm.measurable
  exact (lintegral_selectedAngleMeasure_eq_terminalB spine d _).trans
    (lintegral_pi_angularMeasure _ d _ hF)

end

end Boltzmann.Estimates.MixedFixedRootCompositionReorderWordGraphB
