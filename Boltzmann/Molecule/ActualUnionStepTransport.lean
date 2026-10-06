module

public import Boltzmann.Molecule.ActualUnionResidualRows
public import Boltzmann.Molecule.ActualUnionLocalResidualTransport
public import Boltzmann.Molecule.FiniteTailResidualAlgebra
public import Boltzmann.Molecule.ActualUnionResidualImage
public import Boltzmann.Molecule.PiCoordinateEventTransport

/-!
# One actual scheduled original-union residual substitution

Locked source: Proposition 7.5 and Proposition 8.14 / Remark 8.15,
printed pp.64--67 and 72--74. The masks unite two ORIGINAL selection
masks, not the mask of their atom union. The event is an arbitrary measurable
subevent of the actual complementary strict stratum. After all later
residual rows have been substituted, the current coordinate is changed
using the actual local masked residual law and its ONE radial factor.



The other-coordinate chart retains every original index. A zero local
placeholder is used only to evaluate the incoming pair: actual causal
readback proves that this pair is independent of the current coordinate.
Each section's incoming-time condition is derived from its original event
witness, since the later-row transformation leaves all earlier blocks and
the current signed clock unchanged. Full strict injectivity supplies the
measurability of intermediate images; no new local injectivity is assumed.

All original bottom labels, fixed and empty ends, kinds/masks, signed clocks,
dimensions and real epsilon are retained. No source, diagonal, local-map
law or image-measurability premise is supplied. This proves one actual
step, not the whole finite induction or a global physical/Delta identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualUnionStepTransport

open Classical MeasureTheory Set
open ActualUnionResidualImage UnionScheduleCoordinates
open ActualUnionResidualRows ActualMaskedLocalResidualTransport
open ActualUnionSourcePrefixRecovery MaskedOverlapLocalDisintegration
open ConsumedBranchLocalCompression FiniteTailResidualAlgebra
open PiCoordinateEventTransport
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private instance block_standardBorel (mask : Finset Bool) :
    StandardBorelSpace (CompressedOutput d mask) := by
  letI : StandardBorelSpace (PhasePoint d) := by infer_instance
  change StandardBorelSpace ((Remaining mask → PhasePoint d) × ℝ)
  infer_instance

private instance block_sigmaFinite (mask : Finset Bool) :
    SigmaFinite (volume : Measure (CompressedOutput d mask)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  change SigmaFinite ((Measure.pi fun _ : Remaining mask =>
    (volume : Measure (PhasePoint d))).prod (volume : Measure ℝ))
  infer_instance

/-- The actual step law on the precise later-row image of an arbitrary
measurable strict event. The only event assumptions concern the ORIGINAL
event; every intermediate section, image and local law is derived. -/
theorem map_scheduledStep_tailResidual_image
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (firstSelection secondSelection : Finset M.Atom)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (A : Set (∀ i : Fin M.atomCount,
      CompressedOutput d (unionBranchesAtIndex schedule hpath presentations firstSelection secondSelection i)))
    (measurableA : MeasurableSet A)
    (strict : ∀ blocks ∈ A,
      (scheduleMeasurableEquiv schedule hpath presentations firstSelection secondSelection d).symm blocks ∈
        strictStratum schedule hpath presentations firstSelection secondSelection bottom) :
    let F := scheduledReducedResidual schedule hpath presentations firstSelection secondSelection epsilon bottom
    let B := tailResidual F (index.val + 1) '' A
    Measure.map (step F index)
        (((volume : Measure (∀ i : Fin M.atomCount,
          CompressedOutput d (unionBranchesAtIndex schedule hpath presentations firstSelection secondSelection i))).restrict B).withDensity (fun blocks =>
              scheduledRadialWeight schedule hpath presentations firstSelection secondSelection bottom blocks index)) =
      volume.restrict (step F index '' B) := by
  let E : Fin M.atomCount → Type := fun i =>
    CompressedOutput d (unionBranchesAtIndex schedule hpath presentations firstSelection secondSelection i)
  let F : (∀ i, E i) → (∀ i, E i) :=
    scheduledReducedResidual schedule hpath presentations firstSelection secondSelection epsilon bottom
  let w : (∀ i, E i) → ℝ≥0∞ := fun blocks =>
    scheduledRadialWeight schedule hpath presentations firstSelection secondSelection bottom blocks index
  let B : Set (∀ i, E i) := tailResidual F (index.val + 1) '' A
  let originalChart := scheduleMeasurableEquiv schedule hpath presentations firstSelection secondSelection d
  let chart := coordinateMeasurableEquiv E index
  let incoming : (∀ i, E i) → PhasePoint d × PhasePoint d := fun blocks =>
    scheduledIncoming schedule hpath presentations firstSelection secondSelection bottom blocks index
  change Measure.map (step F index) (((volume : Measure (∀ i, E i)).restrict B).withDensity w) =
    volume.restrict (step F index '' B)
  have measurableF : Measurable F :=
    (measurable_scheduledReducedResidual schedule hpath presentations firstSelection secondSelection epsilon).comp
      (g := fun input : Definition73BottomEndPhaseConfiguration d M × (∀ i, E i) =>
        scheduledReducedResidual schedule hpath presentations firstSelection secondSelection epsilon input.1 input.2)
      (f := fun blocks : ∀ i, E i => (bottom, blocks))
      (measurable_const.prodMk measurable_id)
  have measurableW : Measurable w :=
    (measurable_scheduledRadialWeight schedule hpath presentations firstSelection secondSelection index).comp
      (g := fun input : Definition73BottomEndPhaseConfiguration d M × (∀ i, E i) =>
        scheduledRadialWeight schedule hpath presentations firstSelection secondSelection input.1 input.2 index)
      (f := fun blocks : ∀ i, E i => (bottom, blocks))
      (measurable_const.prodMk measurable_id)
  have causal : ∀ (first second : ∀ i, E i) (i : Fin M.atomCount),
      (∀ j : Fin M.atomCount, j.val ≤ i.val → first j = second j) → F first i = F second i := by
    intro first second i agree
    exact scheduledReducedResidual_eq_of_agree_through
      schedule hpath presentations firstSelection secondSelection epsilon bottom first second i agree
  have injectiveF : Set.InjOn F A := by
    intro first firstA second secondA equal
    apply originalChart.symm.injective
    apply injOn_reducedResidual schedule hpath presentations firstSelection secondSelection epsilon bottom
      (strict first firstA) (strict second secondA)
    exact originalChart.injective equal
  have measurableB : MeasurableSet B :=
    measurableSet_tailResidual_image F causal measurableF (index.val + 1) measurableA injectiveF
  have measurableStepImage : MeasurableSet (step F index '' B) := by
    change MeasurableSet (step F index '' (tailResidual F (index.val + 1) '' A))
    rw [← tailResidual_image_eq_step_image F causal index A]
    exact measurableSet_tailResidual_image F causal measurableF index.val measurableA injectiveF
  have incomingCausal : ∀ first second : ∀ i, E i,
      (∀ j : Fin M.atomCount, j < index → first j = second j) → incoming first = incoming second := by
    intro first second agree
    exact scheduledIncoming_eq_of_agree_before schedule hpath presentations
      firstSelection secondSelection bottom first second index agree
  have otherReader (parameter : ∀ j : {j : Fin M.atomCount // j ≠ index}, E j.val)
      (value : E index) (j : Fin M.atomCount) (different : j ≠ index) :
      chart.symm (parameter, value) j = parameter ⟨j, different⟩ := by
    have readback := congrArg
      (fun pair : (∀ j : {j : Fin M.atomCount // j ≠ index}, E j.val) × E index =>
        pair.1 ⟨j, different⟩) (chart.apply_symm_apply (parameter, value))
    exact readback
  have currentReader (parameter : ∀ j : {j : Fin M.atomCount // j ≠ index}, E j.val)
      (value : E index) : chart.symm (parameter, value) index = value :=
    congrArg Prod.snd (chart.apply_symm_apply (parameter, value))
  have frozenIncoming (parameter : ∀ j : {j : Fin M.atomCount // j ≠ index}, E j.val)
      (value : E index) :
      incoming (chart.symm (parameter, value)) = incoming (chart.symm (parameter, 0)) := by
    apply incomingCausal
    intro j before
    rw [otherReader parameter value j (ne_of_lt before),
      otherReader parameter 0 j (ne_of_lt before)]
  let phi : (∀ j : {j : Fin M.atomCount // j ≠ index}, E j.val) → E index → E index :=
    fun parameter value =>
      localResidualCoordinates (unionBranchesAtIndex schedule hpath presentations firstSelection secondSelection index)
        (M.atomKind (schedule.atomAt index)) epsilon
        (incoming (chart.symm (parameter, 0))) value
  let weight : (∀ j : {j : Fin M.atomCount // j ≠ index}, E j.val) × E index → ℝ≥0∞ :=
    fun pair => w (chart.symm pair)
  have row (parameter : ∀ j : {j : Fin M.atomCount // j ≠ index}, E j.val) (value : E index) :
      F (chart.symm (parameter, value)) index = phi parameter value := by
    dsimp only [F]
    rw [scheduledReducedResidual_apply]
    change localResidualCoordinates _ _ epsilon
      (incoming (chart.symm (parameter, value))) (chart.symm (parameter, value) index) = _
    rw [frozenIncoming, currentReader]
  have measurablePhi : Measurable
      (fun pair : (∀ j : {j : Fin M.atomCount // j ≠ index}, E j.val) × E index =>
        phi pair.1 pair.2) := by
    have same : (fun pair : (∀ j : {j : Fin M.atomCount // j ≠ index}, E j.val) × E index =>
        phi pair.1 pair.2) = fun pair => F (chart.symm pair) index := by
      funext pair
      exact (row pair.1 pair.2).symm
    rw [same]
    exact ((measurable_pi_apply index).comp measurableF).comp chart.symm.measurable
  have measurableWeight : Measurable weight := measurableW.comp chart.symm.measurable
  have conjugate (blocks : ∀ i, E i) :
      chart.symm ((chart blocks).1, phi (chart blocks).1 (chart blocks).2) = step F index blocks := by
    apply chart.injective
    rw [chart.apply_symm_apply]
    apply Prod.ext
    · funext j
      change blocks j.val = step F index blocks j.val
      exact (step_apply_of_ne F index j.val j.property blocks).symm
    · change phi (chart blocks).1 (chart blocks).2 = step F index blocks index
      rw [step_apply_self]
      have same := row (chart blocks).1 (chart blocks).2
      change F (chart.symm (chart blocks)) index = _ at same
      rw [chart.symm_apply_apply] at same
      exact same.symm
  let psi := fun pair : (∀ j : {j : Fin M.atomCount // j ≠ index}, E j.val) × E index =>
    (pair.1, phi pair.1 pair.2)
  have pairMap : psi ∘ chart = chart ∘ step F index := by
    funext blocks
    have same := congrArg chart (conjugate blocks)
    simpa only [MeasurableEquiv.apply_symm_apply, Function.comp_apply] using same
  have pairImage : psi '' (chart '' B) = chart '' (step F index '' B) := by
    rw [← Set.image_comp, pairMap, Set.image_comp]
  have measurablePairImage : MeasurableSet (psi '' (chart '' B)) := by
    rw [pairImage]
    exact chart.measurableSet_image.mpr measurableStepImage
  have sectionLaw (parameter : ∀ j : {j : Fin M.atomCount // j ≠ index}, E j.val) :
      Measure.map (phi parameter)
          (((volume : Measure (E index)).restrict
            {value : E index | (parameter, value) ∈ chart '' B}).withDensity
              (fun value => weight (parameter, value))) =
        volume.restrict (phi parameter '' {value : E index | (parameter, value) ∈ chart '' B}) := by
    have measurableSection : MeasurableSet
        {value : E index | (parameter, value) ∈ chart '' B} :=
      (chart.measurableSet_image.mpr measurableB).preimage (measurable_const.prodMk measurable_id)
    have strictSection : {value : E index | (parameter, value) ∈ chart '' B} ⊆
        Prod.snd ⁻¹' definition73IncomingTimes
          ((incoming (chart.symm (parameter, 0))).1.1 - (incoming (chart.symm (parameter, 0))).2.1)
          ((incoming (chart.symm (parameter, 0))).1.2 - (incoming (chart.symm (parameter, 0))).2.2) := by
      intro value member
      rcases member with ⟨_, ⟨original, originalA, rfl⟩, sameChart⟩
      have reconstructed : chart.symm (parameter, value) = tailResidual F (index.val + 1) original := by
        rw [← sameChart, chart.symm_apply_apply]
      have sameIncoming : incoming (chart.symm (parameter, value)) = incoming original := by
        rw [reconstructed]
        apply incomingCausal
        intro j before
        exact tailResidual_apply_of_lt F (index.val + 1) original j (Nat.lt_succ_of_lt before)
      have sameCurrent : value = original index := by
        have readback := congrArg (fun blocks : ∀ i, E i => blocks index) reconstructed
        rw [currentReader, tailResidual_apply_of_lt F (index.val + 1) original index
          (Nat.lt_succ_self _)] at readback
        exact readback
      have sameFrozen : incoming (chart.symm (parameter, 0)) = incoming original :=
        (frozenIncoming parameter value).symm.trans sameIncoming
      have originalStrict := (mem_strictStratum_iff_incomingTimes
        schedule hpath presentations firstSelection secondSelection bottom original).mp (strict original originalA) index
      change (original index).2 ∈ definition73IncomingTimes
        ((incoming original).1.1 - (incoming original).2.1)
        ((incoming original).1.2 - (incoming original).2.2) at originalStrict
      change value.2 ∈ definition73IncomingTimes _ _
      rw [sameCurrent, sameFrozen]
      exact originalStrict
    have localWeight : (fun value : E index => weight (parameter, value)) =
        fun value => definition73RadialFlux
          ((incoming (chart.symm (parameter, 0))).1.1 - (incoming (chart.symm (parameter, 0))).2.1)
          ((incoming (chart.symm (parameter, 0))).1.2 - (incoming (chart.symm (parameter, 0))).2.2)
          value.2 := by
      funext value
      change definition73RadialFlux
        ((incoming (chart.symm (parameter, value))).1.1 - (incoming (chart.symm (parameter, value))).2.1)
        ((incoming (chart.symm (parameter, value))).1.2 - (incoming (chart.symm (parameter, value))).2.2)
        (chart.symm (parameter, value) index).2 = _
      rw [frozenIncoming, currentReader]
    rw [localWeight]
    exact ActualUnionLocalResidualTransport.map_localResidualCoordinates_radialFlux_event schedule hpath presentations firstSelection secondSelection
      index epsilon (incoming (chart.symm (parameter, 0))) measurableSection strictSection
  have law := map_pi_coordinate_restrict_withDensity_of_sections E
    (fun i => (volume : Measure (E i))) index phi weight B
      measurablePhi measurableB measurableWeight measurablePairImage sectionLaw
  have conjugateMap : (fun blocks : ∀ i, E i =>
      chart.symm ((chart blocks).1, phi (chart blocks).1 (chart blocks).2)) = step F index :=
    funext conjugate
  have pulledWeight : (fun blocks : ∀ i, E i => weight (chart blocks)) = w := by
    funext blocks
    exact congrArg w (chart.symm_apply_apply blocks)
  change Measure.map (fun blocks =>
      chart.symm ((chart blocks).1, phi (chart blocks).1 (chart blocks).2))
      (((volume : Measure (∀ i, E i)).restrict B).withDensity (fun blocks => weight (chart blocks))) =
    volume.restrict ((fun blocks =>
      chart.symm ((chart blocks).1, phi (chart blocks).1 (chart blocks).2)) '' B) at law
  rw [conjugateMap, pulledWeight] at law
  exact law

end

end Boltzmann.Molecule.ActualUnionStepTransport
