module

public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordAlgebra
public import Boltzmann.Molecule.MixedFixedRootCompositionReorderObservation

/-!
# Equation (9.66) and its (9.75) graph form for an actual qualified word

Locked arXiv:2408.07818v3, (9.64)–(9.66), (9.67) and (9.69)–(9.75) (printed
pp. 87–89), Proposition 8.13 and Proposition 8.18 with (8.9) (pp. 72–74),
Definition 7.3(2) (p. 64).

`wordReorder` proves `WordReorderStatement` for a produced
`Proposition97Qualified.Output` without `{33B}` components and positive
epsilon, with ONE choice of geometry per leaf (that of the observation theorem
`exists_observation` on the leaf's refined co-spine):

* the (9.66) identity: the normalized original integral of every measurable
  nonnegative `Q` is the sum over the leaves of the selected-angle integrals of
  the leaf pairing of `B_{N{3}} · Q`;
* the graph form consumed by (9.75): the same normalized integral is at most
  the sum over the leaves of the integrals, normals outermost, then clocks,
  then partner velocities, of the leaf pairing of the ORIGINAL physical product
  of incoming cross sections at the selected source atoms times `Q`, restricted
  to the source parameter graph.

The proof splits the original integral over the word's leaves through each
leaf's own deletion clock restoration and original cell
(`sourceIntegral_eq_sum_restored`), applies the observation identity on each
leaf's target, and reads the parameters and the accumulated cross section of a
target state back on every original state transported to it: on regular
contact the target readers are the source graph's readers and the target
cross-section product is the original physical product
(`fluxProduct`, `incomingFlux_stateTransport`). Original regular contact holds
almost everywhere (Definition 7.3(2)).

Same original `Q`, physical epsilon, original schedule and presentations,
original epsilon normalization; the deleted clocks are restored, not
forgotten; no extra gain factor. Not claimed: leaves with `{33B}` components
or any estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818 ActualODeletionPrefixClockBlock
open ActualNativeFreeSpine ActualNormalThreeAngularChart
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818
open scoped ENNReal BigOperators

noncomputable section

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-! ## The original integral over the leaves -/

/-- **The original integral as the sum of the leaves' restored target
integrals.** For every measurable nonnegative `Q`, the normalized original
integral is the sum over the word's leaves of the normalized actual target
integrals of the leaf's deletion clock restoration of `Q` inside the leaf's
original cell. -/
theorem sourceIntegral_eq_sum_restored (output : Output constants input)
    (hepsilon : 0 < epsilon)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        epsilon) *
        (∫⁻ state, Q state
          ∂sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon) =
      ∑ leaf : Leaf output.word,
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (output.word.target leaf.1).incidence epsilon) *
          ∫⁻ state, restoredObservable (output.word.trace leaf.1) sourceSchedule
              sourcePresentations epsilon ((allEdgeCell output leaf).indicator Q) state
            ∂actualSource (output.word.target leaf.1) (output.word.trace leaf.1).target_wellFormed
              d epsilon := by
  obtain ⟨geometry, -, law⟩ := Blocks.fullRegular_indicator_eq_sum_coSpine output.word
    input.full source.molecule.wellFormed (fun β _ => ⟨.leaf _ _, .leaf _ _⟩)
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) input.dimension
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) input.full
  have hreal : Measurable (fun real => Q (chart real)) := hQ.comp chart.measurable
  have identity := law hd hepsilon (fun real => Q (chart real)) hreal sourceSchedule
    sourcePresentations Set.univ MeasurableSet.univ
  have lhs : sourceSchedule.definition73FullRegularAssociatedLIntegral input.full
      source.molecule.wellFormed.linePathWellFormed sourcePresentations epsilon
      (Set.univ.indicator (fun real => Q (chart real))) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        epsilon) *
        ∫⁻ state, Q state
          ∂sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon := by
    rw [Set.indicator_univ]
    unfold Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
    rw [← sourceSchedule.definition73FullRegularAssociatedMeasure_map_allEdge input.full
        source.molecule.wellFormed.linePathWellFormed sourcePresentations epsilon,
      lintegral_map hQ chart.measurable]
  rw [← lhs, identity, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun b _ => ?_
  refine (lintegral_dirac PUnit.unit _).trans ?_
  refine congrArg (fun value => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
    (output.word.target β).incidence epsilon) * value) ?_
  apply lintegral_congr
  intro state
  have key := leafTest_eq output ⟨β, b⟩ sourceSchedule sourcePresentations Q hQ 1 state
  simp only [one_mul] at key
  exact key

/-! ## One leaf -/

/-- The observation identity of a leaf's refined co-spine at the leaf's
actual target source (the form `exists_observation` supplies). -/
private def LeafLaw (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2) : Prop :=
  ∀ (W : Parameters (wordSpine output leaf no33B).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence) → ℝ≥0∞),
    Measurable W →
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (output.word.target leaf.1).incidence
        epsilon) *
        (∫⁻ state, W (parameterReader (wordSpine output leaf no33B).2 choices orientations
            (targetFull output leaf) d epsilon state,
            (selectedFlux (wordSpine output leaf no33B).2 d epsilon state, state))
          ∂actualSource (output.word.target leaf.1) (output.word.trace leaf.1).target_wellFormed
            d epsilon) =
      ∫⁻ theta, unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
          epsilon theta
          (fun obs => obs.1 * W (parameterProjection (wordSpine output leaf no33B).2 d theta, obs))
        ∂selectedAngleMeasure (wordSpine output leaf no33B).2 d

/-- (9.66) on one leaf: the selected-angle integral of the leaf pairing of
`B_{N{3}} · Q` is the leaf's restored target integral. -/
private theorem leaf_eq966 (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (law : LeafLaw output leaf no33B choices orientations)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    ∫⁻ theta, wordPairing output leaf no33B choices sourceSchedule sourcePresentations theta
        (fun obs => obs.1 * Q obs.2)
      ∂selectedAngleMeasure (wordSpine output leaf no33B).2 d =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (output.word.target leaf.1).incidence
          epsilon) *
        ∫⁻ state, restoredObservable (output.word.trace leaf.1) sourceSchedule
            sourcePresentations epsilon ((allEdgeCell output leaf).indicator Q) state
          ∂actualSource (output.word.target leaf.1) (output.word.trace leaf.1).target_wellFormed
            d epsilon := by
  have hcell : Measurable ((allEdgeCell output leaf).indicator Q) :=
    hQ.indicator (measurableSet_allEdgeCell output leaf)
  have hR : Measurable (restoredObservable (output.word.trace leaf.1) sourceSchedule
      sourcePresentations epsilon ((allEdgeCell output leaf).indicator Q)) :=
    measurable_restoredObservable _ sourceSchedule sourcePresentations epsilon hcell
  have key := law (fun x => restoredObservable (output.word.trace leaf.1) sourceSchedule
    sourcePresentations epsilon ((allEdgeCell output leaf).indicator Q) x.2.2)
    (hR.comp measurable_snd.snd)
  refine Eq.trans ?_ key.symm
  apply lintegral_congr
  intro theta
  unfold wordPairing
  congr 1
  funext obs
  rw [allEdgeCell_indicator_const_mul output leaf obs.1 Q]
  exact congrFun (restoredObservable_const_mul (output.word.trace leaf.1) sourceSchedule
    sourcePresentations epsilon obs.1 _ hcell) obs.2

/-- The (9.75) graph form on one leaf: the leaf's restored target integral of
the regular part of `Q` is at most the selected-angle integral of the leaf
pairing of the original physical product times `Q` on the source graph. -/
private theorem leaf_graph_le (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (law : LeafLaw output leaf no33B choices orientations)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (output.word.target leaf.1).incidence
        epsilon) *
        ∫⁻ state, restoredObservable (output.word.trace leaf.1) sourceSchedule
            sourcePresentations epsilon ((allEdgeCell output leaf).indicator
              ({original : Definition73AllEdgeRealAssociatedVariables d
                  source.molecule.data.incidence | ∀ atom, original ∈
                (sourcePresentations atom).definition73RegularContactStateSet epsilon}.indicator Q))
            state
          ∂actualSource (output.word.target leaf.1) (output.word.trace leaf.1).target_wellFormed
            d epsilon ≤
      ∫⁻ theta, wordPairing output leaf no33B choices sourceSchedule sourcePresentations theta
          (fun obs => (∏ atom ∈ sourceSelectedAtoms output leaf no33B,
              definition73IncomingFlux epsilon
                (obs.2.2 atom, (sourcePresentations atom).incomingPhasePair obs.2.1)) *
            if (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∈
                wordReadbackGraph output leaf no33B choices orientations sourcePresentations
              then Q obs.2 else 0)
        ∂selectedAngleMeasure (wordSpine output leaf no33B).2 d := by
  let trace := output.word.trace leaf.1
  let twf := trace.target_wellFormed
  let spine := (wordSpine output leaf no33B).2
  let Reg : Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
    {original | ∀ atom, original ∈
      (sourcePresentations atom).definition73RegularContactStateSet epsilon}
  let product : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence →
      ℝ≥0∞ := fun original => ∏ atom ∈ sourceSelectedAtoms output leaf no33B,
    definition73IncomingFlux epsilon
      (original.2 atom, (sourcePresentations atom).incomingPhasePair original.1)
  have hproduct : Measurable product :=
    measurable_incomingFluxProduct (sourceSelectedAtoms output leaf no33B) sourcePresentations
      epsilon
  let graph := wordReadbackGraph output leaf no33B choices orientations sourcePresentations
  have hgraph : MeasurableSet graph :=
    measurableSet_wordReadbackGraph output leaf no33B choices orientations sourcePresentations
  -- The source test of a parameter tuple and an accumulated cross section.
  let G : Parameters spine d × ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
    fun point original => (if (point.1, original) ∈ graph then Q original else 0) *
      (if point.2 ≤ product original then 1 else 0)
  have hGjoint : Measurable (fun point : (Parameters spine d × ℝ≥0∞) ×
      Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence =>
      G point.1 point.2) :=
    (Measurable.ite (hgraph.preimage (measurable_fst.fst.prodMk measurable_snd))
        (hQ.comp measurable_snd) measurable_const).mul
      (Measurable.ite (measurableSet_le measurable_fst.snd (hproduct.comp measurable_snd))
        measurable_const measurable_const)
  have hG (point : Parameters spine d × ℝ≥0∞) : Measurable (G point) :=
    (Measurable.ite (hgraph.preimage (measurable_const.prodMk measurable_id)) hQ
        measurable_const).mul
      (Measurable.ite (measurableSet_le measurable_const hproduct) measurable_const
        measurable_const)
  have hcellG : Measurable (fun point : (Parameters spine d × ℝ≥0∞) ×
      Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence =>
      (allEdgeCell output leaf).indicator (G point.1) point.2) := by
    simp only [Set.indicator_apply]
    exact Measurable.ite ((measurableSet_allEdgeCell output leaf).preimage measurable_snd)
      hGjoint measurable_const
  -- The target test.
  let W : Parameters spine d × (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) → ℝ≥0∞ :=
    fun x => restoredObservable trace sourceSchedule sourcePresentations epsilon
      ((allEdgeCell output leaf).indicator (G (x.1, x.2.1))) x.2.2
  have hW : Measurable W := by
    have base := measurable_restoredObservable_parameter trace sourceSchedule
      sourcePresentations epsilon hcellG
    have rearrange : Measurable (fun x : Parameters spine d × (ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) =>
        ((x.1, x.2.1), x.2.2)) :=
      (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
    exact Measurable.comp
      (g := fun input : (Parameters spine d × ℝ≥0∞) ×
          Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence =>
        restoredObservable trace sourceSchedule sourcePresentations epsilon
          (fun original => (allEdgeCell output leaf).indicator (G input.1) original) input.2)
      (f := fun x : Parameters spine d × (ℝ≥0∞ ×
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
      W (parameterReader spine choices orientations (targetFull output leaf) d epsilon state,
          (selectedFlux spine d epsilon state, state)) =
        restoredObservable trace sourceSchedule sourcePresentations epsilon
          ((allEdgeCell output leaf).indicator (Reg.indicator Q)) state := by
    refine restoredObservable_congr_fiber trace sourceSchedule sourcePresentations epsilon
      ((hG _).indicator (measurableSet_allEdgeCell output leaf))
      ((hQ.indicator hReg).indicator (measurableSet_allEdgeCell output leaf)) state ?_
    intro original transported
    by_cases cell : original ∈ allEdgeCell output leaf
    · rw [Set.indicator_of_mem cell, Set.indicator_of_mem cell]
      by_cases regular : original ∈ Reg
      · rw [Set.indicator_of_mem regular]
        have inGraph : (parameterReader spine choices orientations (targetFull output leaf) d
            epsilon state, original) ∈ graph := ⟨regular, by rw [← transported]⟩
        have flux : selectedFlux spine d epsilon state = product original := by
          rw [← transported, fluxProduct spine d epsilon (canonicalFamily twf)
            (trace.stateTransport original)
            (regular_stateTransport trace sourcePresentations (canonicalFamily twf) epsilon
              original regular)]
          simp only [product, sourceSelectedAtoms, Finset.prod_map]
          exact Finset.prod_congr rfl fun atom _ =>
            incomingFlux_stateTransport trace sourcePresentations (canonicalFamily twf) epsilon
              original regular atom
        simp only [G, ite_eq_left inGraph, flux, le_refl, ite_true, mul_one]
      · rw [Set.indicator_of_notMem regular]
        have notGraph : (parameterReader spine choices orientations (targetFull output leaf) d
            epsilon state, original) ∉ graph := fun member => regular member.1
        simp only [G, ite_eq_right notGraph, zero_mul]
    · rw [Set.indicator_of_notMem cell, Set.indicator_of_notMem cell]
  -- (ii) The accumulated cross section is dominated by the physical product.
  have bound (theta : Angles spine d)
      (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence) :
      obs.1 * W (parameterProjection spine d theta, obs) ≤
        restoredObservable trace sourceSchedule sourcePresentations epsilon
          ((allEdgeCell output leaf).indicator (fun original => product original *
            if (parameterProjection spine d theta, original) ∈ graph then Q original else 0))
          obs.2 := by
    have hcell : Measurable ((allEdgeCell output leaf).indicator
        (G (parameterProjection spine d theta, obs.1))) :=
      (hG _).indicator (measurableSet_allEdgeCell output leaf)
    have hright : Measurable ((allEdgeCell output leaf).indicator (fun original =>
        product original *
          if (parameterProjection spine d theta, original) ∈ graph then Q original else 0)) :=
      (hproduct.mul (Measurable.ite (hgraph.preimage (measurable_const.prodMk measurable_id))
        hQ measurable_const)).indicator (measurableSet_allEdgeCell output leaf)
    have scaled := congrFun (restoredObservable_const_mul trace sourceSchedule
      sourcePresentations epsilon obs.1 _ hcell) obs.2
    have hscaled : Measurable (fun original => obs.1 * (allEdgeCell output leaf).indicator
        (G (parameterProjection spine d theta, obs.1)) original) :=
      measurable_const.mul hcell
    refine scaled.symm.le.trans ?_
    refine restoredObservable_mono trace sourceSchedule sourcePresentations epsilon
      hscaled hright (fun original => ?_) obs.2
    dsimp only
    by_cases cell : original ∈ allEdgeCell output leaf
    · rw [Set.indicator_of_mem cell, Set.indicator_of_mem cell]
      simp only [G]
      by_cases le : obs.1 ≤ product original
      · rw [ite_eq_left le, mul_one]
        exact mul_le_mul' le le_rfl
      · rw [ite_eq_right le, mul_zero, mul_zero]
        exact zero_le
    · rw [Set.indicator_of_notMem cell, Set.indicator_of_notMem cell, mul_zero]
  calc ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (output.word.target leaf.1).incidence epsilon) *
        ∫⁻ state, restoredObservable trace sourceSchedule sourcePresentations epsilon
            ((allEdgeCell output leaf).indicator (Reg.indicator Q)) state
          ∂actualSource (output.word.target leaf.1) twf d epsilon =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (output.word.target leaf.1).incidence epsilon) *
        ∫⁻ state, W (parameterReader spine choices orientations (targetFull output leaf) d
            epsilon state, (selectedFlux spine d epsilon state, state))
          ∂actualSource (output.word.target leaf.1) twf d epsilon := by
        congr 1
        exact lintegral_congr fun state => (fiber state).symm
    _ = ∫⁻ theta, unweighted spine choices (targetFull output leaf) d epsilon theta
          (fun obs => obs.1 * W (parameterProjection spine d theta, obs))
        ∂selectedAngleMeasure spine d := law W hW
    _ ≤ ∫⁻ theta, unweighted spine choices (targetFull output leaf) d epsilon theta
          (fun obs => restoredObservable trace sourceSchedule sourcePresentations epsilon
            ((allEdgeCell output leaf).indicator (fun original => product original *
              if (parameterProjection spine d theta, original) ∈ graph then Q original else 0))
            obs.2)
        ∂selectedAngleMeasure spine d :=
        lintegral_mono fun theta => unweighted_mono spine d epsilon (targetFull output leaf)
          choices theta _ _ (bound theta)
    _ = _ := rfl

/-! ## The word -/

/-- **(9.66) and its (9.75) graph form for an actual qualified word, with ONE
choice of geometry** (`WordReorderStatement`), for outputs without `{33B}`
components and positive epsilon. -/
theorem wordReorder (output : Output constants input) (no33B : NoThirtyThreeB output)
    (hepsilon : 0 < epsilon) : WordReorderStatement output no33B := by
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) input.dimension
  have each := fun leaf : Leaf output.word =>
    exists_observation (wordSpine output leaf no33B).2 (targetFull output leaf)
  choose choices orientations witness law using each
  refine ⟨choices, orientations, witness, ?_⟩
  intro sourceSchedule sourcePresentations Q hQ
  have leafLaw (leaf : Leaf output.word) :
      LeafLaw output leaf no33B (choices leaf) (orientations leaf) :=
    fun W hW => law leaf d hd epsilon hepsilon
      (canonicalSchedule (output.word.trace leaf.1).target_wellFormed)
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed) W hW
  refine ⟨?_, ?_⟩
  · rw [sourceIntegral_eq_sum_restored output hepsilon sourceSchedule sourcePresentations Q hQ]
    exact Finset.sum_congr rfl fun leaf _ => (leaf_eq966 output leaf no33B (choices leaf)
      (orientations leaf) (leafLaw leaf) sourceSchedule sourcePresentations Q hQ).symm
  · let Reg : Set (Definition73AllEdgeRealAssociatedVariables d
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
    rw [regular, sourceIntegral_eq_sum_restored output hepsilon sourceSchedule
      sourcePresentations _ (hQ.indicator hReg)]
    refine Finset.sum_le_sum fun leaf _ => ?_
    refine (leaf_graph_le output leaf no33B (choices leaf) (orientations leaf) (leafLaw leaf)
      sourceSchedule sourcePresentations Q hQ).trans (le_of_eq ?_)
    let spine := (wordSpine output leaf no33B).2
    let graph := wordReadbackGraph output leaf no33B (choices leaf) (orientations leaf)
      sourcePresentations
    have hH : Measurable (fun point : Angles spine d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
          source.molecule.data.incidence) =>
        (∏ atom ∈ sourceSelectedAtoms output leaf no33B, definition73IncomingFlux epsilon
            (point.2.2.2 atom, (sourcePresentations atom).incomingPhasePair point.2.2.1)) *
          if (parameterProjection spine d point.1, point.2.2) ∈ graph then Q point.2.2 else 0) :=
      ((measurable_incomingFluxProduct (sourceSelectedAtoms output leaf no33B)
          sourcePresentations epsilon).comp measurable_snd.snd).mul
        (Measurable.ite ((measurableSet_wordReadbackGraph output leaf no33B (choices leaf)
            (orientations leaf) sourcePresentations).preimage
            (((measurable_parameterProjection spine d).comp measurable_fst).prodMk
              measurable_snd.snd))
          (hQ.comp measurable_snd.snd) measurable_const)
    have hF := (measurable_wordPairing output leaf no33B (choices leaf) sourceSchedule
      sourcePresentations hH).comp (terminalCoordinates spine d).symm.measurable
    exact (lintegral_selectedAngleMeasure_eq_terminal spine d _).trans
      (lintegral_pi_angularMeasure _ d _ hF)

end

end Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word
