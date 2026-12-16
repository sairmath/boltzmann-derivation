module

public import Boltzmann.Estimates.Section92ActualCoveredWordOuterIntegral
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordGraph

/-!
# The (9.75) word-rate assembly on the capped sector

The published (9.66)/(9.75) reorder identity distributes the normalized
original integral of every measurable `Q` over the actual word leaves. On
the velocity-capped, end-radius-restricted covered sector, each leaf's
graph-form integral is decomposed over the original bottom lattice cells
by the sector cover, and the per-cell sums are exactly the proved
same-radius lattice outer bounds. The assembly is the literal leaf sum of
those bounds with ONE common full-speed `B` and a per-leaf finite Gaussian
cost.

The end-radius `X` and the velocity cap remain literal: the dyadic
original-end reserve, the high-velocity tail, the original cost/log and
the word count (9.54) are the documented predecessors of the uncapped
whole-`Q` rate. No uncapped sector, no {33B} word and no (9.53) rate is
asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredWord975Assembly

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Reorder
open MixedFixedRootComposition.Reorder.Word ActualProfileCutTree
open ActualCutTreeFinalComponentOrder Section92ActualCanonicalCThreeNativeEvent
open ActualNormalThreeAngularChart Section92ActualCanonicalPrefixJoint
open ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualODeletionPrefixClockBlock (restoredObservable)
open MoleculeData.GeneralCutComponents (generalCutOutputData)
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-! ## Countable sums through the restoration and the remaining operator -/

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

private theorem unweighted_tsum {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpine tree) (epsilon : ℝ) {ι : Type*} [Countable ι] :
    ∀ (full : data.IsFull) (choices : Choices spine)
      (theta : Angles spine d)
      (W : ι → ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      (∀ i, Measurable (W i)) →
      unweighted spine choices full d epsilon theta (fun obs => ∑' i, W i obs) =
        ∑' i, unweighted spine choices full d epsilon theta (W i) := by
  induction spine with
  | @leaf data wf =>
      intro full choices theta W hW
      have unfolded : unweighted (CoSpine.leaf data wf) choices full d epsilon theta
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
      have leafDef : ∀ i, unweighted (CoSpine.leaf data wf) choices full d epsilon theta (W i) =
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
            ∫⁻ state, W i (1, state) ∂actualSource data wf d epsilon := fun i => rfl
      rw [tsum_congr leafDef]
      rw [ENNReal.tsum_mul_left]
  | @kept data wf selection step free next ih =>
      intro full choices theta W hW
      have unfolded : unweighted (CoSpine.kept selection step free next) choices full d epsilon theta
          (fun obs => ∑' i, W i obs) =
          unweighted next choices (generalCutOutput_free_isFull _ wf selection full) d epsilon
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
  | @normalSelect source target deletion shape free next ih =>
      intro full choices theta W hW
      dsimp only [unweighted]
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
      dsimp only [unweighted]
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

private theorem wordPairing_tsum
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    {ι : Type*} [Countable ι]
    (W : ι → ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence → ℝ≥0∞)
    (hW : ∀ i, Measurable (W i)) :
    wordPairing output leaf no33B choices sourceSchedule input.presentations
        theta (fun obs => ∑' i, W i obs) =
      ∑' i, wordPairing output leaf no33B choices sourceSchedule input.presentations
        theta (W i) := by
  unfold wordPairing
  rw [show (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence =>
      restoredObservable (output.word.trace leaf.1) sourceSchedule
        input.presentations p.epsilon
        ((allEdgeCell output leaf).indicator (fun state => (fun obs => ∑' i, W i obs)
          (obs.1, state))) obs.2) =
      fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence =>
        ∑' i, restoredObservable (output.word.trace leaf.1) sourceSchedule
        input.presentations p.epsilon
        ((allEdgeCell output leaf).indicator (fun state => W i (obs.1, state))) obs.2 from
    funext fun obs => by
      have cell : (allEdgeCell output leaf).indicator (fun state => ∑' i, W i (obs.1, state)) =
          fun state => ∑' i, (allEdgeCell output leaf).indicator (fun s => W i (obs.1, s)) state := by
        funext state
        by_cases member : state ∈ allEdgeCell output leaf
        · rw [Set.indicator_of_mem member]
          exact tsum_congr fun i => (Set.indicator_of_mem member (fun s => W i (obs.1, s))).symm
        · rw [Set.indicator_of_notMem member]
          simp_rw [Set.indicator_of_notMem member]
          exact tsum_zero.symm
      rw [cell]
      exact congrFun (restoredObservable_tsum p (output.word.trace leaf.1) sourceSchedule
        input.presentations _
        (fun i => ((hW i).comp (measurable_const.prodMk measurable_id)).indicator
          (measurableSet_allEdgeCell output leaf))) obs.2]
  exact unweighted_tsum (wordSpine output leaf no33B).2 p.epsilon (targetFull output leaf)
    choices theta _
    (fun i => by
      have rewrite : (fun obs => restoredObservable (output.word.trace leaf.1) sourceSchedule
          input.presentations p.epsilon
          ((allEdgeCell output leaf).indicator (fun state => W i (obs.1, state))) obs.2) =
        (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            (output.word.target leaf.1).incidence =>
          (prefixContactSupport (output.word.trace leaf.1)
            input.presentations p.epsilon).indicator
          (fun state => (allEdgeCell output leaf).indicator (fun s => W i (obs.1, s))
            (ActualODeletionContactReconstruction.prefixContactExpansion (output.word.trace leaf.1)
              input.presentations p.epsilon state)) obs.2) := by
        funext obs
        exact congrFun (restoredObservable_eq_indicator (output.word.trace leaf.1)
          sourceSchedule input.presentations p.epsilon _
          (((hW i).comp (measurable_const.prodMk measurable_id)).indicator
            (measurableSet_allEdgeCell output leaf))) obs.2
      rw [rewrite]
      exact (((hW i).comp
          (measurable_fst.prodMk
            ((ActualODeletionContactReconstruction.measurable_prefixContactExpansion
              (output.word.trace leaf.1) input.presentations p.epsilon).comp
              measurable_snd))).indicator
        ((measurableSet_allEdgeCell output leaf).preimage
          ((ActualODeletionContactReconstruction.measurable_prefixContactExpansion
            (output.word.trace leaf.1) input.presentations p.epsilon).comp
            measurable_snd))).ite
        ((measurableSet_prefixContactSupport (output.word.trace leaf.1)
          input.presentations p.epsilon).preimage measurable_snd) measurable_const)

/-! ## The capped payload and its lattice decomposition -/

/-- The original end-radius sector on the all-edge chart. -/
private def endRadiusSector (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(raw.1 edge.1).2‖ ≤ X edge}

private theorem measurableSet_endRadiusSector
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    MeasurableSet (endRadiusSector (source := source) (d := d) X) := by
  unfold endRadiusSector
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  apply measurableSet_le _ measurable_const
  fun_prop

/-- The full velocity cap on the all-edge chart. -/
private def fullVelocityCap (Cv : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∀ edge : source.molecule.data.incidence.Edge,
    ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv}

private theorem measurableSet_fullVelocityCap (Cv : ℝ) :
    MeasurableSet (fullVelocityCap (p := p) (source := source) (d := d) Cv) := by
  unfold fullVelocityCap
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  exact measurableSet_le
    ((measurable_snd.comp ((measurable_pi_apply edge).comp measurable_fst)).norm)
      measurable_const

/-- The radius-and-cap restricted covered weighted payload. -/
private def cappedRadiusPayload (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (Cv beta : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
  (endRadiusSector X).indicator
    ((fullVelocityCap (p := p) (source := source) (d := d) Cv).indicator
      (Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload p hd two f0 finite
        input beta))

private theorem measurable_cappedRadiusPayload
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (cappedRadiusPayload (p := p) (hd := hd) (two := two) (f0 := f0) (finite := finite) (input := input) X Cv beta) := by
  unfold cappedRadiusPayload
  exact ((Section92ActualCoveredWordGaussianAmplitude.measurable_coveredWeightedPlusPayload
    p hd two f0 finite input beta q ell before highest).indicator
      (measurableSet_fullVelocityCap (p := p) Cv)).indicator (measurableSet_endRadiusSector X)

/-- The graph-form test of the capped payload is jointly measurable in the
selected angles and the original observable. -/
private theorem measurable_graphTest_joint
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (fun point : Angles (wordSpine output leaf no33B).2 d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      (∏ atom ∈ sourceSelectedAtoms output leaf no33B,
        definition73IncomingFlux p.epsilon
          (point.2.2.2 atom, (input.presentations atom).incomingPhasePair point.2.2.1)) *
        if (parameterProjection (wordSpine output leaf no33B).2 d point.1, point.2.2) ∈
            wordReadbackGraph output leaf no33B choices orientations input.presentations then
          cappedRadiusPayload (p := p) (hd := hd) (two := two) (f0 := f0) (finite := finite) (input := input) X Cv beta point.2.2 else 0) := by
  have graph : MeasurableSet {point : Angles (wordSpine output leaf no33B).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) |
      (parameterProjection (wordSpine output leaf no33B).2 d point.1, point.2.2) ∈
        wordReadbackGraph output leaf no33B choices orientations input.presentations} :=
    (measurableSet_wordReadbackGraph output leaf no33B choices orientations
      input.presentations).preimage
        (((measurable_parameterProjection (wordSpine output leaf no33B).2 d).comp
          measurable_fst).prodMk measurable_snd.snd)
  have payload := (measurable_cappedRadiusPayload (p := p) (hd := hd) (two := two) (f0 := f0) (finite := finite) (input := input) X Cv beta q ell before
    highest).comp ((measurable_snd.snd) : Measurable (fun point :
      Angles (wordSpine output leaf no33B).2 d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      point.2.2))
  have test : Measurable (fun point : Angles (wordSpine output leaf no33B).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      if (parameterProjection (wordSpine output leaf no33B).2 d point.1, point.2.2) ∈
          wordReadbackGraph output leaf no33B choices orientations input.presentations then
        cappedRadiusPayload (p := p) (hd := hd) (two := two) (f0 := f0) (finite := finite) (input := input) X Cv beta point.2.2 else 0) :=
    payload.ite graph measurable_const
  exact ((measurable_incomingFluxProduct (sourceSelectedAtoms output leaf no33B)
    input.presentations p.epsilon).comp measurable_snd.snd).mul test

/-- The radius-restricted original sector test of one lattice cell is
jointly measurable in the selected angles and the original observable. -/
private theorem measurable_task1Test_joint
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (fun point : Angles (wordSpine output leaf no33B).2 d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(point.2.2.1 edge.1).2‖ ≤ X edge then
        Section92ActualCoveredWordSpeedGaussian.sectorOriginalTest p hd two f0 finite output leaf
          no33B choices orientations point.1 beta alpha Cv point.2 else 0) := by
  have graph : MeasurableSet {point : Angles (wordSpine output leaf no33B).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) |
      (parameterProjection (wordSpine output leaf no33B).2 d point.1, point.2.2) ∈
        wordReadbackGraph output leaf no33B choices orientations input.presentations} :=
    (measurableSet_wordReadbackGraph output leaf no33B choices orientations
      input.presentations).preimage
        (((measurable_parameterProjection (wordSpine output leaf no33B).2 d).comp
          measurable_fst).prodMk measurable_snd.snd)
  have payload := (Section92ActualCoveredWordGaussianAmplitude.measurable_coveredWeightedPlusPayload
    p hd two f0 finite input beta q ell before highest).comp
    ((measurable_snd.snd) : Measurable (fun point : Angles (wordSpine output leaf no33B).2 d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      point.2.2))
  have cap : MeasurableSet {point : Angles (wordSpine output leaf no33B).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) |
      point.2.2 ∈ Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector input alpha ∩
        fullVelocityCap (p := p) (source := source) (d := d) Cv} :=
    ((Section92ActualCoveredOriginalPlusSpatialBox.measurableSet_plusBottomCellSector
      input alpha).inter (measurableSet_fullVelocityCap (p := p) Cv)).preimage measurable_snd.snd
  have test : Measurable (fun point : Angles (wordSpine output leaf no33B).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      if (parameterProjection (wordSpine output leaf no33B).2 d point.1, point.2.2) ∈
          wordReadbackGraph output leaf no33B choices orientations input.presentations then
        (Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector input alpha ∩
          fullVelocityCap (p := p) (source := source) (d := d) Cv).indicator
          (Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload p hd two f0
            finite input beta) point.2.2 else 0) :=
    (payload.indicator cap).ite graph measurable_const
  have whole := ((measurable_incomingFluxProduct (sourceSelectedAtoms output leaf no33B)
    input.presentations p.epsilon).comp measurable_snd.snd).mul test
  exact whole.ite ((measurableSet_endRadiusSector X).preimage measurable_snd.snd) measurable_const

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

/-- One radius-restricted original sector test evaluates at a covered
lattice cell on the word graph. -/
private theorem sectorOriginalTest_eval
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d) (Cv beta : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∈
      wordReadbackGraph output leaf no33B choices orientations input.presentations)
    (cell : obs.2 ∈ Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector input alpha ∩
      fullVelocityCap (p := p) (source := source) (d := d) Cv) :
    Section92ActualCoveredWordSpeedGaussian.sectorOriginalTest p hd two f0 finite output leaf
      no33B choices orientations theta beta alpha Cv obs =
    (∏ atom ∈ sourceSelectedAtoms output leaf no33B, definition73IncomingFlux p.epsilon
        (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
      Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload p hd two f0 finite
        input beta obs.2 := by
  unfold Section92ActualCoveredWordSpeedGaussian.sectorOriginalTest
  rw [ite_eq_left graph]
  show (∏ atom ∈ sourceSelectedAtoms output leaf no33B, definition73IncomingFlux p.epsilon
      (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
    (Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector input alpha ∩
      fullVelocityCap (p := p) (source := source) (d := d) Cv).indicator
      (Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload p hd two f0 finite
        input beta) obs.2 = _
  rw [Set.indicator_of_mem cell]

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

/-- The capped payload vanishes off the radius sector. -/
private theorem cappedRadiusPayload_zero_of_notRadius
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (radius : ¬ ∀ edge : ↥source.molecule.data.incidence.endEdges,
      ‖(raw.1 edge).2‖ ≤ X edge) :
    cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta raw = 0 := by
  unfold cappedRadiusPayload
  rw [Set.indicator_of_notMem (s := endRadiusSector (source := source) (d := d) X) radius]

/-- The positive branch of the lattice cover: at a covered cell on the
word graph, the graph-form capped test is bounded by the witness cell's
radius-restricted original sector test summed over the lattice. -/
private theorem graphTest_le_tsum_task1Test_pos
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (radius : ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge)
    (graph : (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∈
      wordReadbackGraph output leaf no33B choices orientations input.presentations)
    (cap : ∀ edge : source.molecule.data.incidence.Edge,
      ‖(obs.2.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) :
    (∏ atom ∈ sourceSelectedAtoms output leaf no33B,
        definition73IncomingFlux p.epsilon
          (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        (if (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∈
            wordReadbackGraph output leaf no33B choices orientations input.presentations then
          cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta obs.2 else 0) ≤
      ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussian.sectorOriginalTest p hd two f0 finite output leaf
            no33B choices orientations theta beta alpha Cv obs else 0 := by
  obtain ⟨alpha, inside⟩ :=
    Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector_cover input obs.2
  have cell : obs.2 ∈ Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector
      input alpha ∩ fullVelocityCap (p := p) (source := source) (d := d) Cv := ⟨inside, cap⟩
  rw [ite_eq_left graph, cappedRadiusPayload_eval (input := input) p hd two f0 finite X Cv beta obs.2 radius cap]
  exact (le_of_eq (sectorOriginalTest_eval p hd two f0 finite output leaf no33B choices
    orientations theta Cv beta alpha obs graph cell).symm).trans
    ((le_of_eq (ite_eq_left radius).symm).trans (ENNReal.le_tsum (f := fun alpha =>
      if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
        Section92ActualCoveredWordSpeedGaussian.sectorOriginalTest p hd two f0 finite output leaf
          no33B choices orientations theta beta alpha Cv obs else 0) alpha))

/-- The outside-cap branch of the lattice cover: on the graph but beyond the
velocity cap, the capped payload vanishes. -/
private theorem graphTest_le_tsum_task1Test_zero_of_notCap
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∈
      wordReadbackGraph output leaf no33B choices orientations input.presentations)
    (notCap : ¬ ∀ edge : source.molecule.data.incidence.Edge,
      ‖(obs.2.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) :
    (∏ atom ∈ sourceSelectedAtoms output leaf no33B,
        definition73IncomingFlux p.epsilon
          (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        (if (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∈
            wordReadbackGraph output leaf no33B choices orientations input.presentations then
          cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta obs.2 else 0) ≤
      ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussian.sectorOriginalTest p hd two f0 finite output leaf
            no33B choices orientations theta beta alpha Cv obs else 0 := by
  rw [ite_eq_left graph, cappedRadiusPayload_zero_of_notCap (input := input) p hd two f0 finite
      X Cv beta obs.2 notCap, mul_zero]
  exact bot_le

/-- The off-graph branch of the lattice cover: the capped test vanishes. -/
private theorem graphTest_le_tsum_task1Test_zero_of_notGraph
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (notGraph : (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∉
      wordReadbackGraph output leaf no33B choices orientations input.presentations) :
    (∏ atom ∈ sourceSelectedAtoms output leaf no33B,
        definition73IncomingFlux p.epsilon
          (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        (if (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∈
            wordReadbackGraph output leaf no33B choices orientations input.presentations then
          cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta obs.2 else 0) ≤
      ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussian.sectorOriginalTest p hd two f0 finite output leaf
            no33B choices orientations theta beta alpha Cv obs else 0 := by
  rw [ite_eq_right notGraph, mul_zero]
  exact bot_le

/-- The outside-radius branch of the lattice cover: the capped payload
indicator vanishes and both summands of the graph factor are zero. -/
private theorem graphTest_le_tsum_task1Test_zero_of_notRadius
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (notRadius : ¬ ∀ edge : ↥source.molecule.data.incidence.endEdges,
      ‖(obs.2.1 edge.1).2‖ ≤ X edge) :
    (∏ atom ∈ sourceSelectedAtoms output leaf no33B,
        definition73IncomingFlux p.epsilon
          (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        (if (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∈
            wordReadbackGraph output leaf no33B choices orientations input.presentations then
          cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta obs.2 else 0) ≤
      ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussian.sectorOriginalTest p hd two f0 finite output leaf
            no33B choices orientations theta beta alpha Cv obs else 0 := by
  rw [cappedRadiusPayload_zero_of_notRadius (input := input) p hd two f0 finite X Cv beta
      obs.2 notRadius]
  by_cases graph : (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∈
      wordReadbackGraph output leaf no33B choices orientations input.presentations
  · rw [ite_eq_left graph, mul_zero]
    exact bot_le
  · rw [ite_eq_right graph, mul_zero]
    exact bot_le

/-- The graph-form capped test is pointwise bounded by the lattice cell
family of radius-restricted original sector tests, via the sector cover. -/
private theorem graphTest_le_tsum_task1Test
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    (∏ atom ∈ sourceSelectedAtoms output leaf no33B,
        definition73IncomingFlux p.epsilon
          (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        (if (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∈
            wordReadbackGraph output leaf no33B choices orientations input.presentations then
          cappedRadiusPayload (p := p) (hd := hd) (two := two) (f0 := f0) (finite := finite) (input := input) X Cv beta obs.2 else 0) ≤
      ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussian.sectorOriginalTest p hd two f0 finite output leaf
            no33B choices orientations theta beta alpha Cv obs else 0 := by
  by_cases radius : ∀ edge : ↥source.molecule.data.incidence.endEdges,
      ‖(obs.2.1 edge.1).2‖ ≤ X edge
  · by_cases graph : (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∈
        wordReadbackGraph output leaf no33B choices orientations input.presentations
    · by_cases cap : ∀ edge : source.molecule.data.incidence.Edge,
        ‖(obs.2.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv
      · exact graphTest_le_tsum_task1Test_pos p hd two f0 finite output leaf no33B choices
          orientations theta X Cv beta obs radius graph cap
      · exact graphTest_le_tsum_task1Test_zero_of_notCap p hd two f0 finite output leaf no33B
          choices orientations theta X Cv beta obs graph cap
    · exact graphTest_le_tsum_task1Test_zero_of_notGraph p hd two f0 finite output leaf no33B
        choices orientations theta X Cv beta obs graph
  · exact graphTest_le_tsum_task1Test_zero_of_notRadius p hd two f0 finite output leaf no33B
      choices orientations theta X Cv beta obs radius

/-- **The (9.75) word-rate assembly on the capped sector.** One epsilon
threshold is chosen before all parameters, sources and physical times. The
SAME full-speed `B` pays every omitted clock domain once, and each actual
word leaf carries its own finite Gaussian cost. The normalized original
integral of the radius-and-cap restricted covered payload is bounded by the
literal leaf sum of the same-radius lattice outer bounds. -/
theorem exists_actual_word_975_capped_assembly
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
        ∀ (output : Output constants input) (no33B : NoThirtyThreeB output),
          input.tau = p.tau →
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
              ∫⁻ state, cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0) (finite := finite) (input := input) X Cv beta state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon) ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal B * Cf leaf *
              ENNReal.ofReal
                (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                    source.molecule.data.incidence.atomCount *
                  |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                    ((Finset.univ \ selectedTerminalComponents (wordSpine output leaf no33B).2).card
                      : ℝ)) *
                  ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
              volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
                input.tau (Finset.univ \ sourceSelectedAtoms output leaf no33B)) *
              (Measure.pi (fun _ : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) =>
                collisionSphereMeasure d)) Set.univ := by
  obtain ⟨epsilon0, positive, payments⟩ :=
    Section92ActualCoveredWordOuterIntegral.exists_actual_word_lattice_radius_source_outer_bound
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  refine ⟨epsilon0, positive, ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  obtain ⟨B, bOne, clocks, perLeaf⟩ := payments p dimensionEq layersEq GammaEq small
    two f0 finite source family constants input capLayer member
  refine ⟨B, bOne, clocks, ?_⟩
  intro output no33B tau_same q ell before highest T horizon Bq BqNonnegative solutionBound
  let Cf := fun leaf : Leaf output.word => Classical.choose
    (perLeaf output leaf no33B tau_same q ell before highest T horizon Bq BqNonnegative
      solutionBound)
  have leafBound := fun leaf : Leaf output.word => Classical.choose_spec
    (perLeaf output leaf no33B tau_same q ell before highest T horizon Bq BqNonnegative
      solutionBound)
  refine ⟨Cf, fun leaf => (leafBound leaf).1, ?_⟩
  intro sourceSchedule X one
  obtain ⟨geometry, orientations, incoming, law⟩ := wordReorder output no33B p.epsilon_positive
  have measurablePayload := measurable_cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0) (finite := finite) (input := input) X Cv beta q
    ell before highest
  obtain ⟨_id966, bound975⟩ := law sourceSchedule input.presentations
    (cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0) (finite := finite) (input := input) X Cv beta) measurablePayload
  refine bound975.trans ?_
  apply Finset.sum_le_sum
  intro leaf _
  have convert : (∫⁻ omega, ∫⁻ time, ∫⁻ velocity,
      wordPairing output leaf no33B (geometry leaf) sourceSchedule input.presentations
        ((terminalCoordinates (wordSpine output leaf no33B).2 d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal))))
        (fun obs => (∏ atom ∈ sourceSelectedAtoms output leaf no33B,
            definition73IncomingFlux p.epsilon
              (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
          if (parameterProjection (wordSpine output leaf no33B).2 d
              ((terminalCoordinates (wordSpine output leaf no33B).2 d).symm
                (fun terminal => (time terminal, (omega terminal, velocity terminal)))),
              obs.2) ∈
            wordReadbackGraph output leaf no33B (geometry leaf) (orientations leaf)
              input.presentations
          then cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0) (finite := finite) (input := input) X Cv beta obs.2 else 0)
      ∂Measure.pi (fun _ : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) =>
        (volume : Measure (Velocity d)))
      ∂Measure.pi (fun _ : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) =>
        (volume : Measure ℝ))
      ∂Measure.pi (fun _ : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) =>
        HardSphere.collisionSphereMeasure d)) =
    ∫⁻ theta, wordPairing output leaf no33B (geometry leaf) sourceSchedule input.presentations
      theta (fun obs => (∏ atom ∈ sourceSelectedAtoms output leaf no33B,
          definition73IncomingFlux p.epsilon
            (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        if (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∈
          wordReadbackGraph output leaf no33B (geometry leaf) (orientations leaf)
            input.presentations
        then cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0) (finite := finite) (input := input) X Cv beta obs.2 else 0)
      ∂selectedAngleMeasure (wordSpine output leaf no33B).2 d := by
    let F := fun theta => wordPairing output leaf no33B (geometry leaf) sourceSchedule
      input.presentations theta (fun obs => (∏ atom ∈ sourceSelectedAtoms output leaf no33B,
          definition73IncomingFlux p.epsilon
            (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        if (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∈
          wordReadbackGraph output leaf no33B (geometry leaf) (orientations leaf)
            input.presentations
        then cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0) (finite := finite) (input := input) X Cv beta obs.2 else 0)
    have FMeasurable : Measurable F := measurable_wordPairing output leaf no33B (geometry leaf)
      sourceSchedule input.presentations
      (measurable_graphTest_joint p dimension two f0 finite output leaf no33B (geometry leaf)
        (orientations leaf) X Cv beta q ell before highest)
    rw [lintegral_selectedAngleMeasure_eq_terminal (wordSpine output leaf no33B).2 d F]
    exact (lintegral_pi_angularMeasure ↥(selectedTerminalComponents (wordSpine output leaf no33B).2)
      d (fun slots => F ((terminalCoordinates (wordSpine output leaf no33B).2 d).symm slots))
      (FMeasurable.comp (terminalCoordinates (wordSpine output leaf no33B).2 d).symm.measurable)).symm
  rw [convert]
  have perAlpha := fun alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ) =>
    measurable_wordPairing output leaf no33B (geometry leaf) sourceSchedule
      input.presentations
      (measurable_task1Test_joint p dimension two f0 finite output leaf no33B (geometry leaf)
        (orientations leaf) X Cv beta alpha q ell before highest)
  have perAlphaTest : ∀ alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
      ∀ theta : Angles (wordSpine output leaf no33B).2 d,
        Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            source.molecule.data.incidence =>
          if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
            Section92ActualCoveredWordSpeedGaussian.sectorOriginalTest p dimension two f0 finite output
              leaf no33B (geometry leaf) (orientations leaf) theta beta alpha Cv obs else 0) :=
    fun alpha theta =>
      ((Section92ActualCoveredWordSpeedGaussian.measurable_sector_tests p dimension two f0 finite
        output leaf no33B (geometry leaf) (orientations leaf) theta beta Bq alpha Cv q ell
          before highest).1).ite
        ((measurableSet_endRadiusSector X).preimage measurable_snd) measurable_const
  calc
    _ ≤ ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        ∫⁻ theta, wordPairing output leaf no33B (geometry leaf) sourceSchedule input.presentations
          theta (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
              ‖(obs.2.1 edge.1).2‖ ≤ X edge then
            Section92ActualCoveredWordSpeedGaussian.sectorOriginalTest p dimension two f0 finite output
              leaf no33B (geometry leaf) (orientations leaf) theta beta alpha Cv obs else 0)
          ∂selectedAngleMeasure (wordSpine output leaf no33B).2 d := by
      rw [← lintegral_tsum (fun alpha => (perAlpha alpha).aemeasurable)]
      apply lintegral_mono
      intro theta
      exact (wordPairing_mono output leaf no33B (geometry leaf) sourceSchedule
        input.presentations theta
        ((measurable_graphTest_joint p dimension two f0 finite output leaf no33B (geometry leaf)
          (orientations leaf) X Cv beta q ell before highest).comp
          (measurable_const.prodMk measurable_id))
        (Measurable.tsum fun alpha => perAlphaTest alpha theta)
        (fun obs => graphTest_le_tsum_task1Test p dimension two f0 finite output leaf no33B
          (geometry leaf) (orientations leaf) theta X Cv beta obs)).trans_eq
        (wordPairing_tsum p output leaf no33B (geometry leaf) sourceSchedule theta
          (fun alpha obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
              ‖(obs.2.1 edge.1).2‖ ≤ X edge then
            Section92ActualCoveredWordSpeedGaussian.sectorOriginalTest p dimension two f0 finite output
              leaf no33B (geometry leaf) (orientations leaf) theta beta alpha Cv obs else 0)
          (fun alpha => perAlphaTest alpha theta))
    _ ≤ ENNReal.ofReal B * Cf leaf *
        ENNReal.ofReal
          (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
            |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
              ((Finset.univ \ selectedTerminalComponents (wordSpine output leaf no33B).2).card
                : ℝ)) *
            ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
        volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
          input.tau (Finset.univ \ sourceSelectedAtoms output leaf no33B)) *
        (Measure.pi (fun _ : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) =>
          collisionSphereMeasure d)) Set.univ := by
      exact (leafBound leaf).2 (geometry leaf) (orientations leaf) (incoming leaf)
        sourceSchedule X one

end
end Boltzmann.Estimates.Section92ActualCoveredWord975Assembly
