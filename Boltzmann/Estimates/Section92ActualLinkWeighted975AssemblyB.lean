module

public import Boltzmann.Estimates.Section92ActualLinkWeightedOuterB
public import Boltzmann.Estimates.Section92ActualCoveredWord975AssemblyB

/-!
# The (9.75) word-rate assembly on the capped sector from link-weighted sector bounds

Locked arXiv:2408.07818v3: (9.66)–(9.75) (printed pp. 86–89), the remark before
(9.78) (p. 89), the initial-link factor (3.9) (p. 33) and Proposition 9.3(2) with
the lower gaps (9.23) (printed pp. 78–82).

`Section92ActualCoveredWord975AssemblyB.exists_actual_word_975_capped_assembly_of_sectorB`
bounds the normalized original integral of the radius-and-cap restricted covered
payload by the literal leaf sum of the same-radius lattice outer bounds, from a
per-leaf word-sector bound of the unweighted test `sectorSpeedGaussianTestB`; its
per-leaf payment bounds the initial-link factor by one, so the leaf constant
cannot contain an initial-link gain. This module proves the SAME conclusion, with
the SAME `epsilon0`-before-all-parameters quantifier structure and the SAME
full-speed `B`, from a per-leaf bound of the LINK-WEIGHTED test: for every leaf
a finite set `A leaf` of links and a finite constant `Csec leaf` bounding the word
pairing of `sourceLinkWeightB input (A leaf) · sectorSpeedGaussianTestB` at every
lattice label, choice, orientation, schedule and angle
(`exists_actual_word_975_capped_assembly_of_weighted_sectorB`). The proof is the
published one with the per-leaf outer bound read from the weighted outer integral
`exists_actual_word_lattice_radius_source_outer_bound_of_weighted_sectorB`
(`Section92ActualLinkWeightedOuterB`, the same conclusion as the unweighted outer
bound); the private helpers of `Section92ActualCoveredWord975AssemblyB` are copied.
The conclusion reads the radius-and-cap restricted payload through the private copy
`cappedRadiusPayload` (the same body as the published private one, definitionally
`Section92ActualCoveredWordFullAssemblyB.cappedPayload`).

With no links the weight is one (`sourceLinkWeightB_empty`), so the weighted
assembly contains the published one:
`exists_actual_word_975_capped_assembly_of_unweighted_sectorB` restates
`exists_actual_word_975_capped_assembly_of_sectorB` and proves it from the
weighted assembly with `A = fun _ => ∅`.

## Nonclaims

No weighted sector bound, no assignment of links to nodes and no near-event mass
is proved here; no uncapped sector, velocity tail, (9.78) product, (9.53)/(9.54)
rate, producer of `ThirtyThreeBSeparatedOnRestrictionCore` or Proposition 9.7 is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkWeighted975AssemblyB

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
open Section92ActualCoveredWordOuterIntegralB Section92ActualCoveredWord975AssemblyB
open Section92ActualLinkWeightedPaymentB Section92ActualLinkWeightedOuterB
open scoped ENNReal BigOperators

noncomputable section

/-! ## The link weight of no links -/

section Weight

variable {d : ℕ} {source : InitialGainMolecule} {family : Family} {epsilon : ℝ}

/-- **The link weight of the empty set of links is one.** -/
theorem sourceLinkWeightB_empty (input : QualifiedSourceInput source family d epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    sourceLinkWeightB input ∅ raw = 1 :=
  Finset.prod_empty

/-- With no links the link-weighted test is the unweighted test. -/
theorem sourceLinkWeightB_empty_mul (input : QualifiedSourceInput source family d epsilon)
    (test : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence →
      ℝ≥0∞) :
    (fun obs => sourceLinkWeightB input ∅ obs.2 * test obs) = test := by
  funext obs
  rw [sourceLinkWeightB_empty, one_mul]

end Weight

/-! ## The assembly -/

section Assembly

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-! ### Countable sums through the restoration and the remaining operator -/

-- copy of the private restoredObservable_tsum in Section92ActualCoveredWord975AssemblyB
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

-- copy of the private unweighted_tsumB in Section92ActualCoveredWord975AssemblyB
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

-- copy of the private wordPairing_tsumB in Section92ActualCoveredWord975AssemblyB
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

-- copy of the private endRadiusSector in Section92ActualCoveredWord975AssemblyB
/-- The original end-radius sector on the all-edge chart. -/
private def endRadiusSector (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(raw.1 edge.1).2‖ ≤ X edge}

-- copy of the private measurableSet_endRadiusSector in Section92ActualCoveredWord975AssemblyB
private theorem measurableSet_endRadiusSector
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    MeasurableSet (endRadiusSector (source := source) (d := d) X) := by
  unfold endRadiusSector
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  apply measurableSet_le _ measurable_const
  fun_prop

-- copy of the private fullVelocityCap in Section92ActualCoveredWord975AssemblyB
/-- The full velocity cap on the all-edge chart. -/
private def fullVelocityCap (Cv : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∀ edge : source.molecule.data.incidence.Edge,
    ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv}

-- copy of the private measurableSet_fullVelocityCap in Section92ActualCoveredWord975AssemblyB
private theorem measurableSet_fullVelocityCap (Cv : ℝ) :
    MeasurableSet (fullVelocityCap (p := p) (source := source) (d := d) Cv) := by
  unfold fullVelocityCap
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  exact measurableSet_le
    ((measurable_snd.comp ((measurable_pi_apply edge).comp measurable_fst)).norm)
      measurable_const

-- copy of the private cappedRadiusPayload in Section92ActualCoveredWord975AssemblyB
/-- The radius-and-cap restricted covered weighted payload. -/
private def cappedRadiusPayload (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (Cv beta : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
  (endRadiusSector X).indicator
    ((fullVelocityCap (p := p) (source := source) (d := d) Cv).indicator
      (Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload p hd two f0 finite
        input beta))

-- copy of the private measurable_cappedRadiusPayload in Section92ActualCoveredWord975AssemblyB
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

-- copy of the private cappedRadiusPayload_supported in Section92ActualCoveredWord975AssemblyB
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

-- copy of the private measurable_graphTest_jointB in Section92ActualCoveredWord975AssemblyB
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

-- copy of the private measurable_task1Test_jointB in Section92ActualCoveredWord975AssemblyB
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

-- copy of the private cappedRadiusPayload_eval in Section92ActualCoveredWord975AssemblyB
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

-- copy of the private sectorOriginalTest_evalB in Section92ActualCoveredWord975AssemblyB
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

-- copy of the private cappedRadiusPayload_zero_of_notCap in Section92ActualCoveredWord975AssemblyB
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
-- Section92ActualCoveredWord975AssemblyB
/-- The capped payload vanishes off the radius sector. -/
private theorem cappedRadiusPayload_zero_of_notRadius
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (radius : ¬ ∀ edge : ↥source.molecule.data.incidence.endEdges,
      ‖(raw.1 edge.1).2‖ ≤ X edge) :
    cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta raw = 0 := by
  unfold cappedRadiusPayload
  rw [Set.indicator_of_notMem (s := endRadiusSector (source := source) (d := d) X) radius]

-- copy of the private graphTest_le_tsum_task1Test_posB in Section92ActualCoveredWord975AssemblyB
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

-- copy of the private graphTest_le_tsum_task1Test_zero_of_notCapB in
-- Section92ActualCoveredWord975AssemblyB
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

-- copy of the private graphTest_le_tsum_task1Test_zero_of_notGraphB in
-- Section92ActualCoveredWord975AssemblyB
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

-- copy of the private graphTest_le_tsum_task1Test_zero_of_notRadiusB in
-- Section92ActualCoveredWord975AssemblyB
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

-- copy of the private graphTest_le_tsum_task1TestB in Section92ActualCoveredWord975AssemblyB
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

/-- **The (9.75) word-rate assembly on the capped sector from given LINK-WEIGHTED
word-sector bounds, for every output.** The statement of
`Section92ActualCoveredWord975AssemblyB.exists_actual_word_975_capped_assembly_of_sectorB`
with its per-leaf sector hypothesis weighted: one epsilon threshold is chosen
before all parameters, sources and physical times (it contains the Case 3
threshold); the SAME full-speed `B` pays every omitted clock domain once. For
every output, every per-leaf selection and `noTwo`, under (9.23) on GAIN's
goodness restriction, and for every per-leaf finite set `A leaf` of links and
finite constant `Csec leaf` with the word-sector bound of the link-weighted test
`sourceLinkWeightB input (A leaf) · sectorSpeedGaussianTestB` at every lattice
label, choice, orientation, schedule and angle (hypotheses introduced after the
solution bound, so `epsilon0` and `B` precede them), the normalized original
integral of the radius-and-cap restricted covered payload is bounded by the
literal leaf sum of the same-radius lattice outer bounds of the extended refined
co-spines, with the leaf constant `Csec leaf` literally. The conclusion is that
of the unweighted assembly; the proof is the published one with the outer bound
`exists_actual_word_lattice_radius_source_outer_bound_of_weighted_sectorB`.

The Gaussian parameter: `gamma` (with `gammaPositive`, `gammaUpper`,
`gammaReserve`) is the clock-payment parameter of Proposition 9.8 (locked
p. 90), read through the weighted outer bound. The extended fold's Gaussian
parameter and the links' near-event gains enter only through `Csec`. -/
theorem exists_actual_word_975_capped_assembly_of_weighted_sectorB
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
        ∀ (A : Leaf output.word → Finset source.molecule.data.incidence.Link)
          (Csec : Leaf output.word → ℝ≥0∞), (∀ leaf, Csec leaf ≠ ⊤) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d),
            wordPairingB output leaf (select leaf) noTwo choices schedule input.presentations theta
              (fun obs => sourceLinkWeightB input (A leaf) obs.2 *
                Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB p dimension two
                  f0 finite output leaf (select leaf) noTwo choices orientations theta beta Bq
                    alpha Cv obs) ≤ Csec leaf) →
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
    exists_actual_word_lattice_radius_source_outer_bound_of_weighted_sectorB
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
    BqNonnegative solutionBound A Csec finiteSec sector
  -- The same-radius lattice outer bound of every leaf with the leaf constant `Csec leaf`, from the
  -- weighted outer integral with the leaf's links `A leaf`.
  have outer := fun leaf : Leaf output.word =>
    perLeaf output leaf (select leaf) noTwo tau_same q ell before highest T horizon Bq
      BqNonnegative solutionBound (A leaf) (Csec leaf) (finiteSec leaf) (sector leaf)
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

/-- **The unweighted assembly is the case of no links.** The statement of
`Section92ActualCoveredWord975AssemblyB.exists_actual_word_975_capped_assembly_of_sectorB`,
proved from `exists_actual_word_975_capped_assembly_of_weighted_sectorB` with
`A = fun _ => ∅` (`sourceLinkWeightB_empty_mul`). -/
theorem exists_actual_word_975_capped_assembly_of_unweighted_sectorB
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
  obtain ⟨epsilon0, positive, assembly⟩ :=
    exists_actual_word_975_capped_assembly_of_weighted_sectorB
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  refine ⟨epsilon0, positive, ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  obtain ⟨B, bOne, clocks, perOutput⟩ := assembly p dimensionEq layersEq GammaEq small
    two f0 finite source family constants input capLayer member
  refine ⟨B, bOne, clocks, ?_⟩
  intro output select noTwo separated tau_same q ell before highest T horizon Bq
    BqNonnegative solutionBound Csec finiteSec sector
  refine perOutput output select noTwo separated tau_same q ell before highest T horizon Bq
    BqNonnegative solutionBound (fun _ => ∅) Csec finiteSec ?_
  intro leaf alpha choices orientations schedule theta
  rw [sourceLinkWeightB_empty_mul input]
  exact sector leaf alpha choices orientations schedule theta

end Assembly

end

end Boltzmann.Estimates.Section92ActualLinkWeighted975AssemblyB
