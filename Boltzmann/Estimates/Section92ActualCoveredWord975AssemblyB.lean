module

public import Boltzmann.Estimates.Section92ActualCoveredWordOuterIntegralB
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordGraphB
public import Boltzmann.Estimates.Section92ActualThirtyThreeBNodeMassB
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBRestriction
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# The (9.75) word-rate assembly on the capped sector, for every output

Locked arXiv:2408.07818v3, (9.66)–(9.75) (printed pp. 86–89) and
Proposition 9.3(2) with the lower gaps (9.23) (printed pp. 78–82).

`Section92ActualCoveredWord975Assembly` (HUB) for EVERY produced output: the
word leaves may carry `{33B}` components. Every object reading the co-spine is
read on the extended refined co-spine `outputCoSpineBCore output leaf (select leaf)
noTwo`: the leaf pairing `wordPairingB`, the selected-angle law
`selectedAngleMeasureB` with its terminal chart `terminalCoordinatesB`, the
selected terminals `selectedTerminalComponentsB`, the source selected atoms
`sourceSelectedAtomsB`, the source parameter graph `wordReadbackGraphB` and the
second (9.75) test `sectorOriginalTestB`. The capped radius payload, the
end-radius sector, the velocity cap and the lattice cover are the original
ones (none of them reads the co-spine); HUB's private helpers for them are
copied.

The proof is HUB's. The (9.75) graph-form reorder `wordReorderGraphB`
distributes the normalized original integral of the capped payload over the
leaves; on each leaf the graph test is decomposed over the original bottom
lattice cells by the sector cover, and the per-cell sums are the extended
same-radius lattice outer bounds
`exists_actual_word_lattice_radius_source_outer_boundB`. Two inputs of the
extended chain are discharged here, not assumed:

* the `{33B}` node masses of the outer bound, by the producer
  `thirtyThreeBNodeMass_of_restriction`, with the constant
  `ε ^ υ · |log ε| ^ leafKernelMassLogExponent d Cv`;
* (9.23) on the leaf cells for the capped payload (the hypothesis of
  `wordReorderGraphB`), from (9.23) on GAIN's goodness restriction
  `ThirtyThreeBSeparatedOnRestrictionCore output`. A target state at which a
  leaf's cell test of an observable supported in the chart preimage of
  `input.support` does not vanish lies in the goodness restriction of that leaf
  (`mem_restriction_of_supported_cellTest_ne_zero`, the twin of
  `mem_restriction_of_wordCellTest_ne_zeroCore` for such observables), and the
  capped payload is supported there because the covered PLUS payload is.

Both epsilon thresholds are absorbed into the ONE `epsilon0` chosen before all
parameters: the dimension-only Case 3 threshold `nonserialThreshold d`, and the
leaf-kernel threshold at the width `Delta`, which lies below the threshold at
every layer width `tau ≤ Delta` (`leafKernelMassEpsilonThreshold_antitone`).

`exists_actual_word_975_capped_assembly_of_sectorB` is the same assembly from
GIVEN word-sector bounds: a per-leaf finite constant `Csec` with its bound at
every lattice label, choice, orientation, schedule and angle is a hypothesis
after the solution bound (so `epsilon0` and `B` precede it), and the leaf
constant is `Csec leaf` literally. It needs neither the node-mass producer nor
the leaf-kernel threshold nor `p.tau.1 ≤ Delta.1`. Its `gamma` is only the
clock-payment parameter of Proposition 9.8 (p. 90); the extended fold's
Gaussian parameter enters only through `Csec`.
`exists_actual_word_975_capped_assemblyB` is that assembly applied to the
literal fold's constants at the same `gamma`.

## Hypotheses relative to HUB's statement

`NoThirtyThreeB output` is replaced by the per-leaf selection `select`, `noTwo`
(the parameters of `outputCoSpineBCore`) and (9.23) on GAIN's goodness restriction
`ThirtyThreeBSeparatedOnRestrictionCore output` (intended producer: Proposition
9.7's lower no-weak export). Absorbing the width-dependent leaf-kernel
threshold into `epsilon0` needs the physical layer width in the range already
paid by the clock bound, `p.tau.1 ≤ Delta.1`. Everything else is HUB's
statement on the extended objects: one `epsilon0` before all parameters, the
SAME full-speed `B` paying every omitted clock domain once, `X ≥ 1`, the cap
`Cv`, a per-leaf finite constant and the literal leaf sum.

## Nonclaims

No uncapped sector, no velocity tail, no dyadic end-radius reserve, no (9.53)
or (9.54) rate, and no producer of `ThirtyThreeBSeparatedOnRestrictionCore` are
given here; the (9.66) identity is not restated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredWord975AssemblyB

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB ChoicesB OrientationsB AnglesB
  IncomingWitnessB selectedAngleMeasureB nonserialThreshold nonserialThreshold_pos wordCellTest)
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualNormalThreeAngularChart
open ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualODeletionPrefixClockBlock (restoredObservable)
open MoleculeData.GeneralCutComponents (generalCutOutputData)
open Section92ActualSelectedAtomsB Section92ActualWordReadbackB Section92ActualWordPairingB
open MixedFixedRootCompositionReorderWordB MixedFixedRootCompositionReorderWordGraphB
open Section92ActualCoveredWordOuterIntegralB Section92ActualThirtyThreeBNodeMassB
open Section92ThirtyThreeBLeafKernelMass
open scoped ENNReal BigOperators

noncomputable section

/-! ## The leaf-kernel threshold over the layer widths up to `Delta` -/

/-- **The leaf-kernel epsilon threshold is antitone in the layer width**: its
three logarithmic constants are nonnegative multiples of `tau ^ 2` inside
`exp (-max ...)`, so the threshold at `Delta` lies below the threshold at every
layer width `tau ≤ Delta`. -/
theorem leafKernelMassEpsilonThreshold_antitone (d : ℕ) (hd : 2 ≤ d)
    {tau Delta : PositiveLayerWidth} (le : tau.1 ≤ Delta.1) :
    leafKernelMassEpsilonThreshold d hd Delta ≤ leafKernelMassEpsilonThreshold d hd tau := by
  have square : (tau.1 : ℝ) ^ 2 ≤ (Delta.1 : ℝ) ^ 2 :=
    pow_le_pow_left₀ tau.1.coe_nonneg (NNReal.coe_le_coe.mpr le) 2
  simp only [leafKernelMassEpsilonThreshold]
  refine min_le_min le_rfl (min_le_min le_rfl (Real.exp_le_exp.mpr (neg_le_neg
    (max_le_max le_rfl (max_le_max ?_ (max_le_max ?_ ?_))))))
  · exact mul_le_mul_of_nonneg_left square (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_left square (mul_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg (by norm_num) _) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) (by norm_num))
  · exact mul_le_mul_of_nonneg_left square (mul_nonneg (mul_nonneg (by norm_num)
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)

/-! ## (9.23) on the leaf cells from GAIN's goodness restriction -/

section Restriction

open ActualProfileCutTree.P818 NonfullFixedCoordinateTransfer
open ActualODeletionContactReconstruction RawIncidence.OperationTree
open RawIncidence.OperationTree.P818

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **A target state at which a leaf's cell test of an observable supported in
the chart preimage of the qualified support does not vanish lies in GAIN's
goodness restriction of that leaf.** The twin of
`mem_restriction_of_wordCellTest_ne_zeroCore` (stated there for the regular PLUS
observable) for every measurable all-edge observable `U` whose nonzero points
read back into `input.support`, tested on the whole event. -/
theorem mem_restriction_of_supported_cellTest_ne_zero (output : PerLeafCore constants input)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (U : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (hU : Measurable U)
    (supported : ∀ raw, U raw ≠ 0 →
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw ∈
        input.support)
    (β : Branch output.word.preSplit) (b : Branch (output.word.tree β))
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target β).incidence)
    (nonzero : wordCellTest output.word input.full sourceSchedule sourcePresentations epsilon
      (fun real => U (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full
        real)) Set.univ β b state ≠ 0) :
    state ∈ (goodnessContext input output.word ⟨β, b⟩).restriction := by
  have hQ : Measurable (fun s => (Branch.cells β ∩ Set.univ).indicator
      (fun real => U (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full
        real))
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm s)) :=
    ((hU.comp (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full).measurable).indicator
      ((Branch.measurableSet_cells output.word.preSplit_certified β).inter
        MeasurableSet.univ)).comp
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm.measurable
  have restored := Reorder.restoredObservable_eq_indicator (output.word.trace β) sourceSchedule
    sourcePresentations epsilon _ hQ
  unfold wordCellTest at nonzero
  obtain ⟨inCell, restoredNe⟩ := Set.indicator_apply_ne_zero.mp nonzero
  simp only [Function.mem_support, MeasurableEquiv.symm_apply_apply] at restoredNe
  rw [restored] at restoredNe
  obtain ⟨_, valueNe⟩ := Set.indicator_apply_ne_zero.mp restoredNe
  simp only [Function.mem_support] at valueNe
  obtain ⟨⟨inβ, _⟩, payloadNe⟩ := Set.indicator_apply_ne_zero.mp valueNe
  simp only [Function.mem_support, MeasurableEquiv.apply_symm_apply] at payloadNe
  have support := supported _ payloadNe
  set original := (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm
    (prefixContactExpansion (output.word.trace β) sourcePresentations epsilon state) with hOriginal
  have stage : stageMap (output.word.trace β) input.full original =
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        ((output.word.trace β).target_isFull input.full)).symm state := by
    change (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        ((output.word.trace β).target_isFull input.full)).symm
      ((output.word.trace β).stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full original)) = _
    rw [hOriginal, MeasurableEquiv.apply_symm_apply, stateTransport_prefixContactExpansion]
  have cell : (nonfullFixedCoordinateMeasurableEquiv state).1 =
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        ((output.word.trace β).target_isFull input.full)).symm state := rfl
  refine ⟨stageMap (output.word.trace β) input.full original,
    ⟨original, ⟨support, inβ, ?_⟩, rfl⟩, ?_⟩
  · change stageMap (output.word.trace β) input.full original ∈ Branch.cells b
    rw [stage, ← cell]
    exact inCell
  · change definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      ((output.word.trace β).target_isFull input.full)
        (stageMap (output.word.trace β) input.full original) = state
    rw [stage, MeasurableEquiv.apply_symm_apply]

/-- **(9.23) on the leaf cells for every observable supported in the chart
preimage of the qualified support**, from (9.23) on GAIN's goodness
restriction: the hypothesis of `wordReorderGraphB` for such an observable. -/
theorem thirtyThreeBSeparatedOnCell_of_supported (output : PerLeafCore constants input)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (U : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (hU : Measurable U)
    (supported : ∀ raw, U raw ≠ 0 →
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw ∈
        input.support)
    (separated : ThirtyThreeBSeparatedOnRestrictionCore output) :
    ThirtyThreeBSeparatedOnCellCore output sourceSchedule sourcePresentations
      (fun real => U (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full
        real)) Set.univ := by
  intro β b state _ nonzero X hX hB x y atoms
  exact separated ⟨β, b⟩ state
    (mem_restriction_of_supported_cellTest_ne_zero output sourceSchedule sourcePresentations U hU
      supported β b state nonzero) X hX hB x y atoms

end Restriction

/-! ## The assembly -/

section Assembly

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-! ### Countable sums through the restoration and the remaining operator -/

-- copy of the private restoredObservable_tsum in Section92ActualCoveredWord975Assembly
private theorem restoredObservable_tsum {target : MoleculeData}
    (trace : ODeletionPrefix source.molecule.data target)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    {ι : Type*} [Countable ι]
    (Q : ι → Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (hQ : ∀ i, Measurable (Q i)) :
    restoredObservable trace sourceSchedule sourcePresentations p.epsilon
        (fun state => ∑' i, Q i state) =
      fun state => ∑' i, restoredObservable trace sourceSchedule sourcePresentations p.epsilon
        (Q i) state := by
  funext state
  by_cases member : state ∈ prefixContactSupport (d := d) trace sourcePresentations p.epsilon
  · rw [restoredObservable_eq_indicator trace sourceSchedule sourcePresentations p.epsilon _
      (Measurable.tsum hQ), Set.indicator_of_mem member]
    exact tsum_congr fun i => by
      rw [restoredObservable_eq_indicator trace sourceSchedule sourcePresentations p.epsilon _
        (hQ i), Set.indicator_of_mem member]
  · rw [restoredObservable_eq_indicator trace sourceSchedule sourcePresentations p.epsilon _
      (Measurable.tsum hQ), Set.indicator_of_notMem member]
    have zero : ∀ i, restoredObservable trace sourceSchedule sourcePresentations p.epsilon
        (Q i) state = 0 := fun i => by
      rw [restoredObservable_eq_indicator trace sourceSchedule sourcePresentations p.epsilon _
        (hQ i), Set.indicator_of_notMem member]
    rw [show (0 : ℝ≥0∞) = ∑' i, (0 : ℝ≥0∞) from tsum_zero.symm]
    exact tsum_congr fun i => (zero i).symm

-- B mirror of the private unweighted_tsum in Section92ActualCoveredWord975Assembly: a `{33B}`
-- node is summed through its step kernel exactly as a kept node
private theorem unweighted_tsumB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (epsilon : ℝ) {ι : Type*} [Countable ι] :
    ∀ (full : data.IsFull) (choices : ChoicesB spine)
      (theta : AnglesB spine d)
      (W : ι → ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      (∀ i, Measurable (W i)) →
      unweightedB spine choices full d epsilon theta (fun obs => ∑' i, W i obs) =
        ∑' i, unweightedB spine choices full d epsilon theta (W i) := by
  induction spine with
  | @leaf data wf =>
      intro full choices theta W hW
      have unfolded : unweightedB (CoSpineB.leaf data wf) choices full d epsilon theta
          (fun obs => ∑' i, W i obs) =
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
            ∫⁻ state, ∑' i, W i (1, state) ∂actualSource data wf d epsilon := rfl
      rw [unfolded]
      have sectionMeas : ∀ i, Measurable (fun state => W i (1, state)) := fun i =>
        (hW i).comp ((measurable_const (a := (1 : ℝ≥0∞))).prodMk measurable_id)
      have tsumLeaf : (∫⁻ state, ∑' i, W i (1, state) ∂actualSource data wf d epsilon) =
          ∑' i, ∫⁻ state, W i (1, state) ∂actualSource data wf d epsilon :=
        lintegral_tsum (fun i => (sectionMeas i).aemeasurable)
      rw [tsumLeaf]
      have leafDef : ∀ i, unweightedB (CoSpineB.leaf data wf) choices full d epsilon theta (W i) =
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
            ∫⁻ state, W i (1, state) ∂actualSource data wf d epsilon := fun i => rfl
      rw [tsum_congr leafDef]
      rw [ENNReal.tsum_mul_left]
  | @kept data wf selection step free next ih =>
      intro full choices theta W hW
      have unfolded : unweightedB (CoSpineB.kept selection step free next) choices full d epsilon
          theta (fun obs => ∑' i, W i obs) =
          unweightedB next choices (generalCutOutput_free_isFull _ wf selection full) d epsilon
            theta (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
              ∫⁻ output, ∑' i, W i (obs.1, output) ∂step.kernel full d epsilon obs.2) := rfl
      rw [unfolded]
      have expand : (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            (generalCutOutputData data wf selection true).incidence =>
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ output, ∑' i, W i (obs.1, output) ∂step.kernel full d epsilon obs.2) =
          (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
              (generalCutOutputData data wf selection true).incidence =>
            ∑' i, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ output, W i (obs.1, output) ∂step.kernel full d epsilon obs.2) := by
        funext obs
        rw [lintegral_tsum (f := fun i => fun output => W i (obs.1, output))
          (fun i => ((hW i).comp (measurable_prodMk_left (x := obs.1))).aemeasurable)]
        exact ENNReal.tsum_mul_left.symm
      rw [expand]
      have measKept : ∀ i, Measurable (fun obs : ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d
            (generalCutOutputData data wf selection true).incidence =>
          ENNReal.ofReal
          (definition73AssociatedEpsilonFactor d
            (generalCutOutputData data wf selection false).incidence epsilon) *
          ∫⁻ output, W i (obs.1, output) ∂(step.kernel full d epsilon) obs.2) := fun i =>
        measurable_const.mul
          (Measurable.lintegral_kernel_prod_right' (κ := (step.kernel full d epsilon).comap
              Prod.snd measurable_snd)
            (f := fun point : (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData data wf selection true).incidence) ×
              Definition73AllEdgeRealAssociatedVariables d data.incidence => W i (point.1.1, point.2))
            ((hW i).comp (measurable_fst.fst.prodMk measurable_snd)))
      rw [ih (generalCutOutput_free_isFull _ wf selection full) choices theta _ measKept]
      exact tsum_congr fun i => rfl
  | @thirtyThreeB data wf selection leaf free next ih =>
      intro full choices theta W hW
      have unfolded : unweightedB (CoSpineB.thirtyThreeB selection leaf free next) choices full d
          epsilon theta (fun obs => ∑' i, W i obs) =
          unweightedB next choices (generalCutOutput_free_isFull _ wf selection full) d epsilon
            theta (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
              ∫⁻ output, ∑' i, W i (obs.1, output) ∂leaf.stepKernel full d epsilon obs.2) := rfl
      rw [unfolded]
      have expand : (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            (generalCutOutputData data wf selection true).incidence =>
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ output, ∑' i, W i (obs.1, output) ∂leaf.stepKernel full d epsilon obs.2) =
          (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
              (generalCutOutputData data wf selection true).incidence =>
            ∑' i, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ output, W i (obs.1, output) ∂leaf.stepKernel full d epsilon obs.2) := by
        funext obs
        rw [lintegral_tsum (f := fun i => fun output => W i (obs.1, output))
          (fun i => ((hW i).comp (measurable_prodMk_left (x := obs.1))).aemeasurable)]
        exact ENNReal.tsum_mul_left.symm
      rw [expand]
      have measLeaf : ∀ i, Measurable (fun obs : ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d
            (generalCutOutputData data wf selection true).incidence =>
          ENNReal.ofReal
          (definition73AssociatedEpsilonFactor d
            (generalCutOutputData data wf selection false).incidence epsilon) *
          ∫⁻ output, W i (obs.1, output) ∂(leaf.stepKernel full d epsilon) obs.2) := fun i =>
        measurable_const.mul
          (Measurable.lintegral_kernel_prod_right' (κ := (leaf.stepKernel full d epsilon).comap
              Prod.snd measurable_snd)
            (f := fun point : (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData data wf selection true).incidence) ×
              Definition73AllEdgeRealAssociatedVariables d data.incidence => W i (point.1.1, point.2))
            ((hW i).comp (measurable_fst.fst.prodMk measurable_snd)))
      rw [ih (generalCutOutput_free_isFull _ wf selection full) choices theta _ measLeaf]
      exact tsum_congr fun i => rfl
  | @normalSelect source target deletion shape free next ih =>
      intro full choices theta W hW
      dsimp only [unweightedB]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2 _
        (fun i => (hW i).comp (show Measurable (fun obs : ℝ≥0∞ ×
            Definition73AllEdgeRealAssociatedVariables d
              (generalCutOutputData source deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) true).incidence =>
            ((fun point : Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData source deletion.sourceWellFormed
                  (Finset.univ.erase deletion.site.atom) true).incidence × AngularVariables d =>
                flux deletion choices.1 point.1 point.2) (obs.2, theta.1) * obs.1,
              (fun point : Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData source deletion.sourceWellFormed
                  (Finset.univ.erase deletion.site.atom) true).incidence × AngularVariables d =>
                restore deletion choices.1 epsilon point.1 point.2) (obs.2, theta.1))) from by
          have inputMeas : Measurable (fun obs : ℝ≥0∞ ×
              Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData source deletion.sourceWellFormed
                  (Finset.univ.erase deletion.site.atom) true).incidence => (obs.2, theta.1)) :=
            measurable_snd.prodMk (measurable_const (a := theta.1))
          apply Measurable.prodMk
          · exact ((measurable_flux deletion choices.1).comp inputMeas).mul measurable_fst
          · exact (measurable_restore deletion choices.1 epsilon).comp inputMeas))
  | @collisionSelect source wf site kind shape free next ih =>
      intro full choices theta W hW
      dsimp only [unweightedB]
      exact ih (generalCutOutput_free_isFull _ wf (Finset.univ.erase site) full) choices.2
        theta.2 _ (fun i => (hW i).comp (show Measurable (fun obs : ℝ≥0∞ ×
            Definition73AllEdgeRealAssociatedVariables d
              (generalCutOutputData source wf (Finset.univ.erase site) true).incidence =>
            ((fun point : Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData source wf (Finset.univ.erase site) true).incidence ×
                  AngularVariables d =>
                ActualNormalCStepAngular.flux _ wf site full kind shape choices.1 point.1
                  point.2) (obs.2, theta.1) * obs.1,
              (fun point : Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData source wf (Finset.univ.erase site) true).incidence ×
                  AngularVariables d =>
                ActualNormalCStepAngular.restore _ wf site full kind shape choices.1 epsilon
                  point.1 point.2) (obs.2, theta.1))) from by
          have inputMeas : Measurable (fun obs : ℝ≥0∞ ×
              Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData source wf (Finset.univ.erase site) true).incidence =>
              (obs.2, theta.1)) :=
            measurable_snd.prodMk (measurable_const (a := theta.1))
          apply Measurable.prodMk
          · exact ((ActualNormalCStepAngular.measurable_flux _ wf site full kind shape
              choices.1).comp inputMeas).mul measurable_fst
          · exact (ActualNormalCStepAngular.measurable_restore _ wf site full kind shape
              choices.1 epsilon).comp inputMeas))

-- B mirror of the private wordPairing_tsum in Section92ActualCoveredWord975Assembly
private theorem wordPairing_tsumB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    {ι : Type*} [Countable ι]
    (W : ι → ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence → ℝ≥0∞)
    (hW : ∀ i, Measurable (W i)) :
    wordPairingB output leaf select noTwo choices sourceSchedule input.presentations
        theta (fun obs => ∑' i, W i obs) =
      ∑' i, wordPairingB output leaf select noTwo choices sourceSchedule input.presentations
        theta (W i) := by
  unfold wordPairingB
  rw [show (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence =>
      restoredObservable (output.word.trace leaf.1) sourceSchedule
        input.presentations p.epsilon
        ((allEdgeCellCore output leaf).indicator (fun state => (fun obs => ∑' i, W i obs)
          (obs.1, state))) obs.2) =
      fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence =>
        ∑' i, restoredObservable (output.word.trace leaf.1) sourceSchedule
        input.presentations p.epsilon
        ((allEdgeCellCore output leaf).indicator (fun state => W i (obs.1, state))) obs.2 from
    funext fun obs => by
      have cell : (allEdgeCellCore output leaf).indicator (fun state => ∑' i, W i (obs.1, state)) =
          fun state => ∑' i, (allEdgeCellCore output leaf).indicator (fun s => W i (obs.1, s)) state := by
        funext state
        by_cases member : state ∈ allEdgeCellCore output leaf
        · rw [Set.indicator_of_mem member]
          exact tsum_congr fun i => (Set.indicator_of_mem member (fun s => W i (obs.1, s))).symm
        · rw [Set.indicator_of_notMem member]
          simp_rw [Set.indicator_of_notMem member]
          exact tsum_zero.symm
      rw [cell]
      exact congrFun (restoredObservable_tsum p (output.word.trace leaf.1) sourceSchedule
        input.presentations _
        (fun i => ((hW i).comp (measurable_const.prodMk measurable_id)).indicator
          (measurableSet_allEdgeCellCore output leaf))) obs.2]
  exact unweighted_tsumB (outputCoSpineBCore output leaf select noTwo).2 p.epsilon
    (targetFullCore output leaf) choices theta _
    (fun i => by
      have rewrite : (fun obs => restoredObservable (output.word.trace leaf.1) sourceSchedule
          input.presentations p.epsilon
          ((allEdgeCellCore output leaf).indicator (fun state => W i (obs.1, state))) obs.2) =
        (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            (output.word.target leaf.1).incidence =>
          (prefixContactSupport (output.word.trace leaf.1)
            input.presentations p.epsilon).indicator
          (fun state => (allEdgeCellCore output leaf).indicator (fun s => W i (obs.1, s))
            (ActualODeletionContactReconstruction.prefixContactExpansion (output.word.trace leaf.1)
              input.presentations p.epsilon state)) obs.2) := by
        funext obs
        exact congrFun (restoredObservable_eq_indicator (output.word.trace leaf.1)
          sourceSchedule input.presentations p.epsilon _
          (((hW i).comp (measurable_const.prodMk measurable_id)).indicator
            (measurableSet_allEdgeCellCore output leaf))) obs.2
      rw [rewrite]
      exact (((hW i).comp
          (measurable_fst.prodMk
            ((ActualODeletionContactReconstruction.measurable_prefixContactExpansion
              (output.word.trace leaf.1) input.presentations p.epsilon).comp
              measurable_snd))).indicator
        ((measurableSet_allEdgeCellCore output leaf).preimage
          ((ActualODeletionContactReconstruction.measurable_prefixContactExpansion
            (output.word.trace leaf.1) input.presentations p.epsilon).comp
            measurable_snd))).ite
        ((measurableSet_prefixContactSupport (output.word.trace leaf.1)
          input.presentations p.epsilon).preimage measurable_snd) measurable_const)

/-! ### The capped payload and its lattice decomposition -/

-- copy of the private endRadiusSector in Section92ActualCoveredWord975Assembly
/-- The original end-radius sector on the all-edge chart. -/
private def endRadiusSector (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(raw.1 edge.1).2‖ ≤ X edge}

-- copy of the private measurableSet_endRadiusSector in Section92ActualCoveredWord975Assembly
private theorem measurableSet_endRadiusSector
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    MeasurableSet (endRadiusSector (source := source) (d := d) X) := by
  unfold endRadiusSector
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  apply measurableSet_le _ measurable_const
  fun_prop

-- copy of the private fullVelocityCap in Section92ActualCoveredWord975Assembly
/-- The full velocity cap on the all-edge chart. -/
private def fullVelocityCap (Cv : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∀ edge : source.molecule.data.incidence.Edge,
    ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv}

-- copy of the private measurableSet_fullVelocityCap in Section92ActualCoveredWord975Assembly
private theorem measurableSet_fullVelocityCap (Cv : ℝ) :
    MeasurableSet (fullVelocityCap (p := p) (source := source) (d := d) Cv) := by
  unfold fullVelocityCap
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  exact measurableSet_le
    ((measurable_snd.comp ((measurable_pi_apply edge).comp measurable_fst)).norm)
      measurable_const

-- copy of the private cappedRadiusPayload in Section92ActualCoveredWord975Assembly
/-- The radius-and-cap restricted covered weighted payload. -/
private def cappedRadiusPayload (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (Cv beta : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
  (endRadiusSector X).indicator
    ((fullVelocityCap (p := p) (source := source) (d := d) Cv).indicator
      (Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload p hd two f0 finite
        input beta))

-- copy of the private measurable_cappedRadiusPayload in Section92ActualCoveredWord975Assembly
private theorem measurable_cappedRadiusPayload
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (cappedRadiusPayload (p := p) (hd := hd) (two := two) (f0 := f0)
      (finite := finite) (input := input) X Cv beta) := by
  unfold cappedRadiusPayload
  exact ((Section92ActualCoveredWordGaussianAmplitude.measurable_coveredWeightedPlusPayload
    p hd two f0 finite input beta q ell before highest).indicator
      (measurableSet_fullVelocityCap (p := p) Cv)).indicator (measurableSet_endRadiusSector X)

/-- The capped payload is supported in the chart preimage of the qualified
support: it is supported in that of the covered PLUS payload. -/
private theorem cappedRadiusPayload_supported
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (nonzero : cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta raw ≠ 0) :
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw ∈
      input.support := by
  unfold cappedRadiusPayload at nonzero
  have capped := (Set.indicator_apply_ne_zero.mp nonzero).2
  rw [Function.mem_support] at capped
  have weighted := (Set.indicator_apply_ne_zero.mp capped).2
  rw [Function.mem_support] at weighted
  have plain : Section92ActualCoveredOriginalPlusSource.coveredPlusPayload p hd two f0 finite
      input raw ≠ 0 := by
    intro zero
    apply weighted
    simp only [Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload, zero,
      zero_mul]
  unfold Section92ActualCoveredOriginalPlusSource.coveredPlusPayload at plain
  have member := Set.mem_of_indicator_ne_zero plain
  exact member

-- B mirror of the private measurable_graphTest_joint in Section92ActualCoveredWord975Assembly
/-- The graph-form test of the capped payload is jointly measurable in the
selected angles and the original observable. -/
private theorem measurable_graphTest_jointB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (fun point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
        definition73IncomingFlux p.epsilon
          (point.2.2.2 atom, (input.presentations atom).incomingPhasePair point.2.2.1)) *
        if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d point.1,
            point.2.2) ∈
            wordReadbackGraphB output leaf select noTwo choices orientations
              input.presentations then
          cappedRadiusPayload (p := p) (hd := hd) (two := two) (f0 := f0) (finite := finite)
            (input := input) X Cv beta point.2.2 else 0) := by
  have graph : MeasurableSet {point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) |
      (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d point.1, point.2.2) ∈
        wordReadbackGraphB output leaf select noTwo choices orientations input.presentations} :=
    (measurableSet_wordReadbackGraphB output leaf select noTwo choices orientations
      input.presentations).preimage
        (((measurable_parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d).comp
          measurable_fst).prodMk measurable_snd.snd)
  have payload := (measurable_cappedRadiusPayload (p := p) (hd := hd) (two := two) (f0 := f0)
    (finite := finite) (input := input) X Cv beta q ell before highest).comp
    ((measurable_snd.snd) : Measurable (fun point :
      AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      point.2.2))
  have test : Measurable (fun point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d point.1,
          point.2.2) ∈
          wordReadbackGraphB output leaf select noTwo choices orientations input.presentations then
        cappedRadiusPayload (p := p) (hd := hd) (two := two) (f0 := f0) (finite := finite)
          (input := input) X Cv beta point.2.2 else 0) :=
    payload.ite graph measurable_const
  exact ((measurable_incomingFluxProduct (sourceSelectedAtomsB output leaf select noTwo)
    input.presentations p.epsilon).comp measurable_snd.snd).mul test

-- B mirror of the private measurable_task1Test_joint in Section92ActualCoveredWord975Assembly
/-- The radius-restricted original sector test of one lattice cell is
jointly measurable in the selected angles and the original observable. -/
private theorem measurable_task1Test_jointB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (fun point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(point.2.2.1 edge.1).2‖ ≤ X edge then
        Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p hd two f0 finite output leaf
          select noTwo choices orientations point.1 beta alpha Cv point.2 else 0) := by
  have graph : MeasurableSet {point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) |
      (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d point.1, point.2.2) ∈
        wordReadbackGraphB output leaf select noTwo choices orientations input.presentations} :=
    (measurableSet_wordReadbackGraphB output leaf select noTwo choices orientations
      input.presentations).preimage
        (((measurable_parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d).comp
          measurable_fst).prodMk measurable_snd.snd)
  have payload := (Section92ActualCoveredWordGaussianAmplitude.measurable_coveredWeightedPlusPayload
    p hd two f0 finite input beta q ell before highest).comp
    ((measurable_snd.snd) : Measurable (fun point :
        AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      point.2.2))
  have cap : MeasurableSet {point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) |
      point.2.2 ∈ Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector input alpha ∩
        fullVelocityCap (p := p) (source := source) (d := d) Cv} :=
    ((Section92ActualCoveredOriginalPlusSpatialBox.measurableSet_plusBottomCellSector
      input alpha).inter (measurableSet_fullVelocityCap (p := p) Cv)).preimage measurable_snd.snd
  have test : Measurable (fun point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d point.1,
          point.2.2) ∈
          wordReadbackGraphB output leaf select noTwo choices orientations input.presentations then
        (Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector input alpha ∩
          fullVelocityCap (p := p) (source := source) (d := d) Cv).indicator
          (Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload p hd two f0
            finite input beta) point.2.2 else 0) :=
    (payload.indicator cap).ite graph measurable_const
  have whole := ((measurable_incomingFluxProduct (sourceSelectedAtomsB output leaf select noTwo)
    input.presentations p.epsilon).comp measurable_snd.snd).mul test
  exact whole.ite ((measurableSet_endRadiusSector X).preimage measurable_snd.snd) measurable_const

-- copy of the private cappedRadiusPayload_eval in Section92ActualCoveredWord975Assembly
/-- The capped payload evaluates to the plain weighted payload on the
radius-and-cap sector. -/
private theorem cappedRadiusPayload_eval
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (radius : ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(raw.1 edge.1).2‖ ≤ X edge)
    (cap : ∀ edge : source.molecule.data.incidence.Edge,
      ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) :
    cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta raw =
      Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload p hd two f0 finite
        input beta raw := by
  unfold cappedRadiusPayload
  rw [Set.indicator_of_mem (s := endRadiusSector (source := source) (d := d) X) radius,
    Set.indicator_of_mem (s := fullVelocityCap (p := p) (source := source) (d := d) Cv) cap]

-- B mirror of the private sectorOriginalTest_eval in Section92ActualCoveredWord975Assembly
/-- One radius-restricted original sector test evaluates at a covered
lattice cell on the word graph. -/
private theorem sectorOriginalTest_evalB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (Cv beta : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations input.presentations)
    (cell : obs.2 ∈ Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector input alpha ∩
      fullVelocityCap (p := p) (source := source) (d := d) Cv) :
    Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p hd two f0 finite output leaf
      select noTwo choices orientations theta beta alpha Cv obs =
    (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo, definition73IncomingFlux p.epsilon
        (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
      Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload p hd two f0 finite
        input beta obs.2 := by
  unfold Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB
  rw [ite_eq_left graph]
  show (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo, definition73IncomingFlux p.epsilon
      (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
    (Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector input alpha ∩
      fullVelocityCap (p := p) (source := source) (d := d) Cv).indicator
      (Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload p hd two f0 finite
        input beta) obs.2 = _
  rw [Set.indicator_of_mem cell]

-- copy of the private cappedRadiusPayload_zero_of_notCap in Section92ActualCoveredWord975Assembly
/-- The capped payload vanishes off the cap sector. -/
private theorem cappedRadiusPayload_zero_of_notCap
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (cap : ¬ ∀ edge : source.molecule.data.incidence.Edge,
      ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) :
    cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta raw = 0 := by
  unfold cappedRadiusPayload
  rw [Set.indicator_apply, Set.indicator_of_notMem
    (s := fullVelocityCap (p := p) (source := source) (d := d) Cv) cap]
  simp

-- copy of the private cappedRadiusPayload_zero_of_notRadius in
-- Section92ActualCoveredWord975Assembly
/-- The capped payload vanishes off the radius sector. -/
private theorem cappedRadiusPayload_zero_of_notRadius
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (radius : ¬ ∀ edge : ↥source.molecule.data.incidence.endEdges,
      ‖(raw.1 edge.1).2‖ ≤ X edge) :
    cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta raw = 0 := by
  unfold cappedRadiusPayload
  rw [Set.indicator_of_notMem (s := endRadiusSector (source := source) (d := d) X) radius]

-- B mirror of the private graphTest_le_tsum_task1Test_pos in
-- Section92ActualCoveredWord975Assembly
/-- The positive branch of the lattice cover: at a covered cell on the
word graph, the graph-form capped test is bounded by the witness cell's
radius-restricted original sector test summed over the lattice. -/
private theorem graphTest_le_tsum_task1Test_posB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (radius : ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge)
    (graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations input.presentations)
    (cap : ∀ edge : source.molecule.data.incidence.Edge,
      ‖(obs.2.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) :
    (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
        definition73IncomingFlux p.epsilon
          (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        (if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
            wordReadbackGraphB output leaf select noTwo choices orientations
              input.presentations then
          cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta obs.2 else 0) ≤
      ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p hd two f0 finite output
            leaf select noTwo choices orientations theta beta alpha Cv obs else 0 := by
  obtain ⟨alpha, inside⟩ :=
    Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector_cover input obs.2
  have cell : obs.2 ∈ Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector
      input alpha ∩ fullVelocityCap (p := p) (source := source) (d := d) Cv := ⟨inside, cap⟩
  rw [ite_eq_left graph, cappedRadiusPayload_eval (input := input) p hd two f0 finite X Cv beta obs.2
    radius cap]
  exact (le_of_eq (sectorOriginalTest_evalB p hd two f0 finite output leaf select noTwo choices
    orientations theta Cv beta alpha obs graph cell).symm).trans
    ((le_of_eq (ite_eq_left radius).symm).trans (ENNReal.le_tsum
      (f := fun alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ) =>
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p hd two f0 finite output
            leaf select noTwo choices orientations theta beta alpha Cv obs else 0) alpha))

-- B mirror of the private graphTest_le_tsum_task1Test_zero_of_notCap in
-- Section92ActualCoveredWord975Assembly
/-- The outside-cap branch of the lattice cover: on the graph but beyond the
velocity cap, the capped payload vanishes. -/
private theorem graphTest_le_tsum_task1Test_zero_of_notCapB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations input.presentations)
    (notCap : ¬ ∀ edge : source.molecule.data.incidence.Edge,
      ‖(obs.2.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) :
    (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
        definition73IncomingFlux p.epsilon
          (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        (if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
            wordReadbackGraphB output leaf select noTwo choices orientations
              input.presentations then
          cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta obs.2 else 0) ≤
      ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p hd two f0 finite output
            leaf select noTwo choices orientations theta beta alpha Cv obs else 0 := by
  rw [ite_eq_left graph, cappedRadiusPayload_zero_of_notCap (input := input) p hd two f0 finite
      X Cv beta obs.2 notCap, mul_zero]
  exact bot_le

-- B mirror of the private graphTest_le_tsum_task1Test_zero_of_notGraph in
-- Section92ActualCoveredWord975Assembly
/-- The off-graph branch of the lattice cover: the capped test vanishes. -/
private theorem graphTest_le_tsum_task1Test_zero_of_notGraphB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (notGraph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta,
      obs.2) ∉ wordReadbackGraphB output leaf select noTwo choices orientations
        input.presentations) :
    (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
        definition73IncomingFlux p.epsilon
          (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        (if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
            wordReadbackGraphB output leaf select noTwo choices orientations
              input.presentations then
          cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta obs.2 else 0) ≤
      ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p hd two f0 finite output
            leaf select noTwo choices orientations theta beta alpha Cv obs else 0 := by
  rw [ite_eq_right notGraph, mul_zero]
  exact bot_le

-- B mirror of the private graphTest_le_tsum_task1Test_zero_of_notRadius in
-- Section92ActualCoveredWord975Assembly
/-- The outside-radius branch of the lattice cover: the capped payload
indicator vanishes and both summands of the graph factor are zero. -/
private theorem graphTest_le_tsum_task1Test_zero_of_notRadiusB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (notRadius : ¬ ∀ edge : ↥source.molecule.data.incidence.endEdges,
      ‖(obs.2.1 edge.1).2‖ ≤ X edge) :
    (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
        definition73IncomingFlux p.epsilon
          (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        (if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
            wordReadbackGraphB output leaf select noTwo choices orientations
              input.presentations then
          cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta obs.2 else 0) ≤
      ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p hd two f0 finite output
            leaf select noTwo choices orientations theta beta alpha Cv obs else 0 := by
  rw [cappedRadiusPayload_zero_of_notRadius (input := input) p hd two f0 finite X Cv beta
      obs.2 notRadius]
  by_cases graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta,
      obs.2) ∈ wordReadbackGraphB output leaf select noTwo choices orientations
        input.presentations
  · rw [ite_eq_left graph, mul_zero]
    exact bot_le
  · rw [ite_eq_right graph, mul_zero]
    exact bot_le

-- B mirror of the private graphTest_le_tsum_task1Test in Section92ActualCoveredWord975Assembly
/-- The graph-form capped test is pointwise bounded by the lattice cell
family of radius-restricted original sector tests, via the sector cover. -/
private theorem graphTest_le_tsum_task1TestB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
        definition73IncomingFlux p.epsilon
          (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        (if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
            wordReadbackGraphB output leaf select noTwo choices orientations
              input.presentations then
          cappedRadiusPayload (p := p) (hd := hd) (two := two) (f0 := f0) (finite := finite)
            (input := input) X Cv beta obs.2 else 0) ≤
      ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p hd two f0 finite output
            leaf select noTwo choices orientations theta beta alpha Cv obs else 0 := by
  by_cases radius : ∀ edge : ↥source.molecule.data.incidence.endEdges,
      ‖(obs.2.1 edge.1).2‖ ≤ X edge
  · by_cases graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta,
        obs.2) ∈ wordReadbackGraphB output leaf select noTwo choices orientations
          input.presentations
    · by_cases cap : ∀ edge : source.molecule.data.incidence.Edge,
        ‖(obs.2.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv
      · exact graphTest_le_tsum_task1Test_posB p hd two f0 finite output leaf select noTwo
          choices orientations theta X Cv beta obs radius graph cap
      · exact graphTest_le_tsum_task1Test_zero_of_notCapB p hd two f0 finite output leaf select
          noTwo choices orientations theta X Cv beta obs graph cap
    · exact graphTest_le_tsum_task1Test_zero_of_notGraphB p hd two f0 finite output leaf select
        noTwo choices orientations theta X Cv beta obs graph
  · exact graphTest_le_tsum_task1Test_zero_of_notRadiusB p hd two f0 finite output leaf select
      noTwo choices orientations theta X Cv beta obs radius

/-! ### The assembly -/

/-- **The (9.75) word-rate assembly on the capped sector from given word-sector
bounds, for every output.** One epsilon threshold is chosen before all
parameters, sources and physical times; it contains the Case 3 threshold. The
SAME full-speed `B` pays every omitted clock domain once. For every output,
every per-leaf selection and `noTwo`, under (9.23) on GAIN's goodness
restriction, and for every per-leaf finite constant `Csec` with its
word-sector bound at every lattice label, choice, orientation, schedule and
angle (hypotheses introduced after the solution bound, so `epsilon0` and `B`
precede them), the normalized original integral of the radius-and-cap
restricted covered payload is bounded by the literal leaf sum of the
same-radius lattice outer bounds of the extended refined co-spines, with the
leaf constant `Csec leaf` literally.

The Gaussian parameter: `gamma` (with `gammaPositive`, `gammaUpper`,
`gammaReserve`) is the clock-payment parameter of Proposition 9.8 (locked
p. 90), read through `exists_actual_word_lattice_radius_source_outer_bound_of_sectorB`.
The extended fold's Gaussian parameter enters only through `Csec`. Neither the
leaf-kernel threshold nor the layer-width range `p.tau.1 ≤ Delta.1` is needed
here: both serve only the producer of the `{33B}` node masses, which lies
inside the producer of `Csec`. -/
theorem exists_actual_word_975_capped_assembly_of_sectorB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
          ∀ omitted : Finset source.molecule.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              source.molecule.data.layers tau omitted) ≤
              ENNReal.ofReal (((Real.sqrt gamma)⁻¹ *
                (let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
                 let A := c * (1 + 8 * (Gamma : ℝ))
                 Real.exp (64 * A ^ 3) * c) * (Delta.1 : ℝ)) ^
                source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                  ((max (max 0 Cv + 2)
                    (((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ) + 1)) *
                    ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
        ∀ (output : PerLeafCore constants input) (select : Leaf output.word → ℕ → Bool)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau →
        ∀ (q : TimeDependentDensity d) (ell : ℕ),
          ActualCoveredProposition61Before p dimension two f0 finite beta q ell →
          source.molecule.data.layers.bounds.ellHi ≤ ell →
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (Csec : Leaf output.word → ℝ≥0∞), (∀ leaf, Csec leaf ≠ ⊤) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d),
            wordPairingB output leaf (select leaf) noTwo choices schedule input.presentations theta
              (Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB p dimension two
                f0 finite output leaf (select leaf) noTwo choices orientations theta beta Bq alpha
                  Cv) ≤ Csec leaf) →
          ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0)
                  (finite := finite) (input := input) X Cv beta state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon) ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal B * Csec leaf *
              ENNReal.ofReal
                (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                    source.molecule.data.incidence.atomCount *
                  |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                    ((Finset.univ \ selectedTerminalComponentsB
                      (outputCoSpineBCore output leaf (select leaf) noTwo).2).card : ℝ)) *
                  ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
              volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
                input.tau (Finset.univ \ sourceSelectedAtomsB output leaf (select leaf) noTwo)) *
              (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
                collisionSphereMeasure d)) Set.univ := by
  obtain ⟨epsilon0, positive, payments⟩ :=
    exists_actual_word_lattice_radius_source_outer_bound_of_sectorB
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  refine ⟨min epsilon0 (nonserialThreshold d), lt_min positive (nonserialThreshold_pos d), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  have smallOuter : p.epsilon ≤ epsilon0 := small.trans (min_le_left _ _)
  have smallNonserial : p.epsilon ≤ nonserialThreshold d := small.trans (min_le_right _ _)
  obtain ⟨B, bOne, clocks, perLeaf⟩ := payments p dimensionEq layersEq GammaEq smallOuter
    two f0 finite source family constants input capLayer member
  refine ⟨B, bOne, clocks, ?_⟩
  intro output select noTwo separated tau_same q ell before highest T horizon Bq
    BqNonnegative solutionBound Csec finiteSec sector
  -- The same-radius lattice outer bound of every leaf with the leaf constant `Csec leaf`.
  have outer := fun leaf : Leaf output.word =>
    perLeaf output leaf (select leaf) noTwo tau_same q ell before highest T horizon Bq
      BqNonnegative solutionBound (Csec leaf) (finiteSec leaf) (sector leaf)
  intro sourceSchedule X one
  obtain ⟨geometry, orientations, incoming, law⟩ :=
    wordReorderGraphB output select noTwo p.epsilon_positive smallNonserial
  have measurablePayload := measurable_cappedRadiusPayload (p := p) (hd := dimension)
    (two := two) (f0 := f0) (finite := finite) (input := input) X Cv beta q ell before highest
  -- (9.23) on the leaf cells for the capped payload.
  have separatedCell := thirtyThreeBSeparatedOnCell_of_supported output sourceSchedule
    input.presentations
    (cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0) (finite := finite)
      (input := input) X Cv beta) measurablePayload
    (cappedRadiusPayload_supported p dimension two f0 finite X Cv beta) separated
  have bound975 := law sourceSchedule input.presentations
    (cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0) (finite := finite)
      (input := input) X Cv beta) measurablePayload separatedCell
  refine bound975.trans ?_
  apply Finset.sum_le_sum
  intro leaf _
  have convert : (∫⁻ omega, ∫⁻ time, ∫⁻ velocity,
      wordPairingB output leaf (select leaf) noTwo (geometry leaf) sourceSchedule
        input.presentations
        ((terminalCoordinatesB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal))))
        (fun obs => (∏ atom ∈ sourceSelectedAtomsB output leaf (select leaf) noTwo,
            definition73IncomingFlux p.epsilon
              (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
          if (parameterProjectionB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d
              ((terminalCoordinatesB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d).symm
                (fun terminal => (time terminal, (omega terminal, velocity terminal)))),
              obs.2) ∈
            wordReadbackGraphB output leaf (select leaf) noTwo (geometry leaf) (orientations leaf)
              input.presentations
          then cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0)
            (finite := finite) (input := input) X Cv beta obs.2 else 0)
      ∂Measure.pi (fun _ : ↥(selectedTerminalComponentsB
        (outputCoSpineBCore output leaf (select leaf) noTwo).2) => (volume : Measure (Velocity d)))
      ∂Measure.pi (fun _ : ↥(selectedTerminalComponentsB
        (outputCoSpineBCore output leaf (select leaf) noTwo).2) => (volume : Measure ℝ))
      ∂Measure.pi (fun _ : ↥(selectedTerminalComponentsB
        (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
        HardSphere.collisionSphereMeasure d)) =
    ∫⁻ theta, wordPairingB output leaf (select leaf) noTwo (geometry leaf) sourceSchedule
      input.presentations theta
      (fun obs => (∏ atom ∈ sourceSelectedAtomsB output leaf (select leaf) noTwo,
          definition73IncomingFlux p.epsilon
            (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        if (parameterProjectionB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d theta,
            obs.2) ∈
          wordReadbackGraphB output leaf (select leaf) noTwo (geometry leaf) (orientations leaf)
            input.presentations
        then cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0)
          (finite := finite) (input := input) X Cv beta obs.2 else 0)
      ∂selectedAngleMeasureB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d := by
    let F := fun theta => wordPairingB output leaf (select leaf) noTwo (geometry leaf)
      sourceSchedule input.presentations theta
      (fun obs => (∏ atom ∈ sourceSelectedAtomsB output leaf (select leaf) noTwo,
          definition73IncomingFlux p.epsilon
            (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        if (parameterProjectionB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d theta,
            obs.2) ∈
          wordReadbackGraphB output leaf (select leaf) noTwo (geometry leaf) (orientations leaf)
            input.presentations
        then cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0)
          (finite := finite) (input := input) X Cv beta obs.2 else 0)
    have FMeasurable : Measurable F := measurable_wordPairingB output leaf (select leaf) noTwo
      (geometry leaf) sourceSchedule input.presentations
      (measurable_graphTest_jointB p dimension two f0 finite output leaf (select leaf) noTwo
        (geometry leaf) (orientations leaf) X Cv beta q ell before highest)
    rw [lintegral_selectedAngleMeasure_eq_terminalB
      (outputCoSpineBCore output leaf (select leaf) noTwo).2 d F]
    exact (lintegral_pi_angularMeasure ↥(selectedTerminalComponentsB
        (outputCoSpineBCore output leaf (select leaf) noTwo).2) d
      (fun slots => F ((terminalCoordinatesB
        (outputCoSpineBCore output leaf (select leaf) noTwo).2 d).symm slots))
      (FMeasurable.comp (terminalCoordinatesB
        (outputCoSpineBCore output leaf (select leaf) noTwo).2 d).symm.measurable)).symm
  rw [convert]
  have perAlpha := fun alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ) =>
    measurable_wordPairingB output leaf (select leaf) noTwo (geometry leaf) sourceSchedule
      input.presentations
      (measurable_task1Test_jointB p dimension two f0 finite output leaf (select leaf) noTwo
        (geometry leaf) (orientations leaf) X Cv beta alpha q ell before highest)
  have perAlphaTest : ∀ alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
      ∀ theta : AnglesB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d,
        Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            source.molecule.data.incidence =>
          if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
            Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p dimension two f0 finite
              output leaf (select leaf) noTwo (geometry leaf) (orientations leaf) theta beta alpha
              Cv obs else 0) :=
    fun alpha theta =>
      ((Section92ActualCoveredWordSpeedGaussianB.measurable_sector_testsB p dimension two f0
        finite output leaf (select leaf) noTwo (geometry leaf) (orientations leaf) theta beta Bq
          alpha Cv q ell before highest).1).ite
        ((measurableSet_endRadiusSector X).preimage measurable_snd) measurable_const
  calc
    _ ≤ ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        ∫⁻ theta, wordPairingB output leaf (select leaf) noTwo (geometry leaf) sourceSchedule
          input.presentations theta
          (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
              ‖(obs.2.1 edge.1).2‖ ≤ X edge then
            Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p dimension two f0 finite
              output leaf (select leaf) noTwo (geometry leaf) (orientations leaf) theta beta alpha
              Cv obs else 0)
          ∂selectedAngleMeasureB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d := by
      rw [← lintegral_tsum (fun alpha => (perAlpha alpha).aemeasurable)]
      apply lintegral_mono
      intro theta
      exact (wordPairing_monoB output leaf (select leaf) noTwo (geometry leaf) sourceSchedule
        input.presentations theta
        ((measurable_graphTest_jointB p dimension two f0 finite output leaf (select leaf) noTwo
          (geometry leaf) (orientations leaf) X Cv beta q ell before highest).comp
          (measurable_const.prodMk measurable_id))
        (Measurable.tsum fun alpha => perAlphaTest alpha theta)
        (fun obs => graphTest_le_tsum_task1TestB p dimension two f0 finite output leaf
          (select leaf) noTwo (geometry leaf) (orientations leaf) theta X Cv beta obs)).trans_eq
        (wordPairing_tsumB p output leaf (select leaf) noTwo (geometry leaf) sourceSchedule theta
          (fun alpha obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
              ‖(obs.2.1 edge.1).2‖ ≤ X edge then
            Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p dimension two f0 finite
              output leaf (select leaf) noTwo (geometry leaf) (orientations leaf) theta beta alpha
              Cv obs else 0)
          (fun alpha => perAlphaTest alpha theta))
    _ ≤ ENNReal.ofReal B * Csec leaf *
        ENNReal.ofReal
          (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
            |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
              ((Finset.univ \ selectedTerminalComponentsB
                (outputCoSpineBCore output leaf (select leaf) noTwo).2).card : ℝ)) *
            ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
        volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
          input.tau (Finset.univ \ sourceSelectedAtomsB output leaf (select leaf) noTwo)) *
        (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
          (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
          collisionSphereMeasure d)) Set.univ :=
      outer leaf (geometry leaf) (orientations leaf) (incoming leaf) sourceSchedule X one

/-- **The (9.75) word-rate assembly on the capped sector, for every output.**
One epsilon threshold is chosen before all parameters, sources and physical
times; it contains the Case 3 threshold and the leaf-kernel threshold at the
width `Delta`. The SAME full-speed `B` pays every omitted clock domain once,
and each actual word leaf carries its own finite Gaussian cost. For every
output, every per-leaf selection and `noTwo`, under (9.23) on GAIN's goodness
restriction and for a physical layer width at most `Delta`, the normalized
original integral of the radius-and-cap restricted covered payload is bounded
by the literal leaf sum of the same-radius lattice outer bounds of the extended
refined co-spines. -/
theorem exists_actual_word_975_capped_assemblyB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
          ∀ omitted : Finset source.molecule.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              source.molecule.data.layers tau omitted) ≤
              ENNReal.ofReal (((Real.sqrt gamma)⁻¹ *
                (let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
                 let A := c * (1 + 8 * (Gamma : ℝ))
                 Real.exp (64 * A ^ 3) * c) * (Delta.1 : ℝ)) ^
                source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                  ((max (max 0 Cv + 2)
                    (((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ) + 1)) *
                    ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
        ∀ (output : PerLeafCore constants input) (select : Leaf output.word → ℕ → Bool)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau → p.tau.1 ≤ Delta.1 →
        ∀ (q : TimeDependentDensity d) (ell : ℕ),
          ActualCoveredProposition61Before p dimension two f0 finite beta q ell →
          source.molecule.data.layers.bounds.ellHi ≤ ell →
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∃ Cf : Leaf output.word → ℝ≥0∞, (∀ leaf, Cf leaf ≠ ⊤) ∧
          ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0)
                  (finite := finite) (input := input) X Cv beta state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon) ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal B * Cf leaf *
              ENNReal.ofReal
                (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                    source.molecule.data.incidence.atomCount *
                  |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                    ((Finset.univ \ selectedTerminalComponentsB
                      (outputCoSpineBCore output leaf (select leaf) noTwo).2).card : ℝ)) *
                  ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
              volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
                input.tau (Finset.univ \ sourceSelectedAtomsB output leaf (select leaf) noTwo)) *
              (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
                collisionSphereMeasure d)) Set.univ := by
  obtain ⟨epsilon0, positive, assembly⟩ :=
    exists_actual_word_975_capped_assembly_of_sectorB
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  refine ⟨min epsilon0 (min (nonserialThreshold d)
      (leafKernelMassEpsilonThreshold d dimension Delta)),
    lt_min positive (lt_min (nonserialThreshold_pos d)
      (leafKernelMassEpsilonThreshold_pos d dimension Delta)), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  have smallAssembly : p.epsilon ≤ epsilon0 := small.trans (min_le_left _ _)
  have smallNonserial : p.epsilon ≤ nonserialThreshold d :=
    small.trans ((min_le_right _ _).trans (min_le_left _ _))
  have smallLeafDelta : p.epsilon ≤ leafKernelMassEpsilonThreshold d dimension Delta :=
    small.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨B, bOne, clocks, perOutput⟩ := assembly p dimensionEq layersEq GammaEq smallAssembly
    two f0 finite source family constants input capLayer member
  refine ⟨B, bOne, clocks, ?_⟩
  intro output select noTwo separated tau_same tauRange q ell before highest T horizon Bq
    BqNonnegative solutionBound
  have smallLeaf : p.epsilon ≤ leafKernelMassEpsilonThreshold d dimension input.tau := by
    rw [tau_same]
    exact smallLeafDelta.trans (leafKernelMassEpsilonThreshold_antitone d dimension tauRange)
  -- The word-sector bound of every leaf from the literal extended fold at the SAME `gamma`, with
  -- the `{33B}` node masses at every lattice label, choice, orientation, schedule and angle from
  -- (9.23) on the goodness restriction.
  have gammaTerminal : gamma ≤ beta / 10 := gammaReserve.trans (by linarith)
  have sectors := fun leaf : Leaf output.word =>
    Section92ActualCanonicalCThreeNativeEventB.covered_speed_gaussian_actual_word_sector_uniform_lattice_boundB
      p dimension two f0 finite output leaf (select leaf) noTwo tau_same beta betaPositive gamma
      gammaPositive gammaTerminal q ell before highest T horizon Bq BqNonnegative solutionBound
      Cv _
      (fun alpha choices orientations schedule theta =>
        thirtyThreeBNodeMass_of_restriction p dimension two f0 finite output leaf (select leaf)
          noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
          highest T horizon Bq BqNonnegative solutionBound alpha Cv separated smallLeaf
          smallNonserial)
  refine ⟨fun leaf => Classical.choose (sectors leaf),
    fun leaf => (Classical.choose_spec (sectors leaf)).1, ?_⟩
  exact perOutput output select noTwo separated tau_same q ell before highest T horizon Bq
    BqNonnegative solutionBound (fun leaf => Classical.choose (sectors leaf))
    (fun leaf => (Classical.choose_spec (sectors leaf)).1)
    (fun leaf => (Classical.choose_spec (sectors leaf)).2)

end Assembly

end

end Boltzmann.Estimates.Section92ActualCoveredWord975AssemblyB
