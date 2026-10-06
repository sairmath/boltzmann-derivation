module

public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordB
public import Boltzmann.Molecule.MixedFixedRootCompositionReorderObservation
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBLaws

/-!
# The (9.66) observation law on the extended co-spine

Locked arXiv:2408.07818v3, (9.64)–(9.75) with the cross sections `B_{N{3}}`
of (9.65) (printed pp. 87–89), Definitions 8.11 and 8.12 (the free output of
a cut and the copied boundary of its fixed output, pp. 70–72), Proposition
8.18 (p. 74) and Proposition 9.3(2) with its printed Case 3 (pp. 78–82).

The `{33B}`-carrying analog of `MixedFixedRootCompositionReorderObservation`
for the extended co-spine `CoSpineB`: a `thirtyThreeB` node is a `{33B}` leaf
integrated by its step kernel `TwoSidedLeaf.stepKernel` at the CURRENT free
state, exactly as a kept leaf; it adds no selected coordinate, and every
reader (`parameterReaderB`, `selectedFluxB`, `restrictionB`) descends through
the actual free-output reader of its cut.

**Free readback at a `{33B}` node.** The `{33B}` step kernel is a recovered
step kernel, so the literal whole-cut free reader returns the supplied free
state on every fiber. With the proved one-step law `thirtyThreeBStepLaw_all`,
the normalized original source of an observation of the parent state AND its
free reader, times the leaf's (9.23) separation factor read on the parent's
fixed output, is the free output's normalized source of the leaf's
normalized step-kernel integral at the SAME current free state
(`TwoSidedLeaf.lintegral_joint_readbackB`).

**The observation induction** (`exists_observationB`). One choice of
geometry precedes the dimension, `ε`, the schedule, the presentations and
the test. In every dimension at least two, for every positive `ε` below the
Case 3 thresholds (`SmallB`; no condition without Case 3 leaves) and every
measurable joint test `W` of the selected parameters, the recursive
cross-section product and the complete original state, the normalized
original law of `W (reader, selectedFlux, state)` times the (9.23)
restriction factor `restrictionB` (identically one without Case 3 leaves)
equals the selected-angle integral of the extended remaining operator
`unweightedB` applied to `B · W (projection, (B, state))`. The selected nodes
use the existing one-step angular laws and head readers of the original
observation law, the kept nodes the existing joint readback
(`KeptStep.lintegral_joint_readback`), the `{33B}` nodes the joint readback
above; the restriction factor of the later nodes is a function of the free
output state and is carried through every node by the same readbacks.

**The cross-section product** (`selectedFluxB_eq_original_product_of_regular`,
`fluxProductB`). On a state in regular contact for every atom, the recursive
product `selectedFluxB` is the physical product of the incoming fluxes over
`selectedAtomsB`, for every presentation family.

## Nonclaims

No kernel is reordered and no mass identity is asserted. The restriction
factor is not discharged here (that is
`lintegral_mul_restrictionB_of_separated`, from (9.23) on the cell). No
`NoThirtyThreeB` is assumed. Relative to the original observation law the
dimension condition is `2 ≤ d` and `SmallB` is required; both are exactly the
conditions of the extended composition `compositionB`, where the `{33B}`
one-step laws are proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNativeKeptFreeReadback
open scoped ENNReal ProbabilityTheory

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-! ## Free readback at a `{33B}` node -/

-- copy of TwoSidedLeaf.ae_stepKernel_freeReader in Section92ActualCanonicalPrefixJointB
-- (not imported: that module lies downstream of the observation law)
private theorem TwoSidedLeaf.ae_stepKernel_freeReader {data : MoleculeData}
    {wf : data.WellFormed} {selection : Finset data.incidence.Atom}
    (leaf : TwoSidedLeaf (Out data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (Out data wf selection true).incidence) :
    ∀ᵐ output ∂leaf.stepKernel full d epsilon state,
      freeReader data wf selection d output = state := by
  unfold TwoSidedLeaf.stepKernel twoSidedStepKernel
  exact ae_recoveredStepKernel_freeReader data wf selection full d _ state

/-- **The joint readback at one `{33B}` node**: the normalized original
source of an observation of the parent state AND its free reader, times the
leaf's (9.23) separation factor read on the parent's fixed output (one for a
serial leaf), equals the free output's normalized source of the leaf's
normalized step-kernel integral, with the SAME current free state in place of
the reader. In every dimension at least two and below the leaf's epsilon
threshold (none for a serial leaf). -/
theorem TwoSidedLeaf.lintegral_joint_readbackB {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom}
    (leaf : TwoSidedLeaf (Out data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (full : data.IsFull) {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (small : leaf.Small d epsilon)
    (F : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hF : Measurable F) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ output, F (freeReader data wf selection d output, output) *
            leaf.separationFactor d epsilon (leafReader data wf selection d output)
          ∂actualSource data wf d epsilon) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (Out data wf selection true).incidence epsilon) *
        ∫⁻ state, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (Out data wf selection false).incidence epsilon) *
          ∫⁻ output, F (state, output) ∂leaf.stepKernel full d epsilon state
          ∂actualSource (Out data wf selection true)
            (generalCutOutputData_wellFormed data wf selection true) d epsilon := by
  have observed : Measurable (fun output : Definition73AllEdgeRealAssociatedVariables d
      data.incidence => F (freeReader data wf selection d output, output)) :=
    hF.comp ((measurable_freeReader data wf selection d).prodMk measurable_id)
  rw [thirtyThreeBStepLaw_all leaf full d hd epsilon he small _ observed]
  congr 1
  apply lintegral_congr
  intro state
  congr 1
  apply lintegral_congr_ae
  filter_upwards [TwoSidedLeaf.ae_stepKernel_freeReader leaf full d epsilon state]
    with output readback
  rw [readback]

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

namespace Boltzmann.Molecule.MixedFixedRootComposition.ReorderB

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularChart ActualNativeKeptFreeReadback
open RawIncidence.Definition73AtomBranchPresentation
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.ThirtyThreeB
open Boltzmann.Estimates.Section92ActualWordReadbackB
open Boltzmann.Estimates.Section92ActualWordPairingB
open Boltzmann.Estimates.Section92ActualSelectedAtomsB
open Boltzmann.Estimates.MixedFixedRootCompositionReorderWordB
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

-- copy of the private sFinite_actualSource in MixedFixedRootCompositionReorderObservation
private instance sFinite_actualSource (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) : SFinite (actualSource data wf d epsilon) :=
  (canonicalSchedule wf).sFinite_definition73ScheduledRegularJointMeasure
    (canonicalFamily wf) epsilon

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-! ## Measurability -/

-- copy of the private measurable_step_observation_parameter in
-- MixedFixedRootCompositionReorderObservation
private theorem measurable_step_observation_parameter
    {X Y Theta : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Theta]
    (c : ℝ≥0∞) (K : Kernel X Y) [IsSFiniteKernel K]
    {H : Theta × (ℝ≥0∞ × Y) → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun input : Theta × (ℝ≥0∞ × X) =>
      c * ∫⁻ output, H (input.1, (input.2.1, output)) ∂K input.2.2) := by
  let lifted : Kernel (Theta × (ℝ≥0∞ × X)) Y :=
    K.comap (fun input => input.2.2) measurable_snd.snd
  letI : IsSFiniteKernel lifted := by dsimp only [lifted]; infer_instance
  have hBody : Measurable (fun point : (Theta × (ℝ≥0∞ × X)) × Y =>
      H (point.1.1, (point.1.2.1, point.2))) :=
    hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
  have integral : Measurable (fun input : Theta × (ℝ≥0∞ × X) =>
      ∫⁻ output, H (input.1, (input.2.1, output)) ∂K input.2.2) := by
    simpa only [lifted, Kernel.comap_apply] using
      (hBody.lintegral_kernel_prod_right' (κ := lifted))
  exact measurable_const.mul integral

-- copy of the private measurable_currentFlux in MixedFixedRootCompositionReorderObservation
private theorem measurable_currentFlux (data : MoleculeData) (wf : data.WellFormed)
    (atom : data.incidence.Atom) (d : ℕ) (epsilon : ℝ) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73IncomingFlux epsilon
        (state.2 atom, (canonicalFamily wf atom).incomingPhasePair state.1)) := by
  have measurableFlux : Measurable (definition73IncomingFlux (d := d) epsilon) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  exact measurableFlux.comp
    (((measurable_pi_apply atom).comp measurable_snd).prodMk
      ((canonicalFamily wf atom).measurable_incomingPhasePair.comp measurable_fst))

/-- The recursive cross-section product of the extended co-spine is
measurable on the complete current original carrier. -/
theorem measurable_selectedFluxB (spine : CoSpineB tree) (d : ℕ) (epsilon : ℝ) :
    Measurable (selectedFluxB spine d epsilon) := by
  induction spine with
  | leaf _ _ => exact measurable_const
  | @kept data wf selection step free next ih =>
      exact ih.comp (measurable_freeReader _ wf selection d)
  | @thirtyThreeB data wf selection leaf free next ih =>
      exact ih.comp (measurable_freeReader _ wf selection d)
  | normalSelect deletion shape free next ih =>
      exact (measurable_currentFlux _ deletion.sourceWellFormed deletion.site.atom d epsilon).mul
        (ih.comp (measurable_freeReader _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d))
  | collisionSelect path site kind shape free next ih =>
      exact (measurable_currentFlux _ path site d epsilon).mul
        (ih.comp (measurable_freeReader _ path (Finset.univ.erase site) d))

/-- The extended remaining operator with a test reading the parameter
projection of the angles is jointly measurable. -/
private theorem measurable_parameter_unweightedB (spine : CoSpineB tree)
    (choices : ChoicesB spine) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    {Theta : Type*} [MeasurableSpace Theta]
    {H : Theta × (ParametersB spine d × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence)) → ℝ≥0∞}
    (hH : Measurable H) :
    Measurable (fun input : Theta × AnglesB spine d =>
      unweightedB spine choices full d epsilon input.2
        (fun obs => H (input.1, (parameterProjectionB spine d input.2, obs)))) := by
  let body : (Theta × ParametersB spine d) × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞ :=
    fun point => H (point.1.1, (point.1.2, point.2))
  have hBody : Measurable body :=
    hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have whole := measurable_unweighted_parameterB spine d epsilon full choices hBody
  exact whole.comp
    (f := fun input : Theta × AnglesB spine d =>
      ((input.1, parameterProjectionB spine d input.2), input.2))
    ((measurable_fst.prodMk
      ((measurable_parameterProjectionB spine d).comp measurable_snd)).prodMk measurable_snd)

/-! ## The observation induction -/

/-- The canonical observation law of an extended co-spine (actual source),
with the (9.23) restriction factor. -/
private def CanonicalObservationB (spine : CoSpineB tree) (choices : ChoicesB spine)
    (orientations : OrientationsB spine) (full : data.IsFull) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon → SmallB spine d epsilon →
    ∀ W : ParametersB spine d × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞,
    Measurable W →
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, W (parameterReaderB spine choices orientations full d epsilon state,
          (selectedFluxB spine d epsilon state, state)) * restrictionB spine d epsilon state
        ∂actualSource data wf d epsilon) =
      ∫⁻ theta, unweightedB spine choices full d epsilon theta
          (fun obs => obs.1 * W (parameterProjectionB spine d theta, obs))
        ∂selectedAngleMeasureB spine d

/-- Prepending one selected angle to a canonical observation law with the
restriction factor of the tail. -/
private theorem prepend_selectedB (spine : CoSpineB tree) (choices : ChoicesB spine)
    (orientations : OrientationsB spine) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (tailLaw : ∀ W : ParametersB spine d × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞,
      Measurable W →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, W (parameterReaderB spine choices orientations full d epsilon state,
            (selectedFluxB spine d epsilon state, state)) * restrictionB spine d epsilon state
          ∂actualSource data wf d epsilon) =
        ∫⁻ theta, unweightedB spine choices full d epsilon theta
            (fun obs => obs.1 * W (parameterProjectionB spine d theta, obs))
          ∂selectedAngleMeasureB spine d)
    (G : (ParametersB spine d × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence)) ×
      AngularVariables d → ℝ≥0∞) (hG : Measurable G) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ theta, ∫⁻ state,
        G ((parameterReaderB spine choices orientations full d epsilon state,
          (selectedFluxB spine d epsilon state, state)), theta) *
          restrictionB spine d epsilon state
        ∂actualSource data wf d epsilon ∂angularMeasure d) =
      ∫⁻ pair, unweightedB spine choices full d epsilon pair.2
          (fun obs => obs.1 * G ((parameterProjectionB spine d pair.2, obs), pair.1))
        ∂(angularMeasure d).prod (selectedAngleMeasureB spine d) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hBody : Measurable (fun point : AngularVariables d × (ParametersB spine d × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence)) =>
      point.2.2.1 * G (point.2, point.1)) :=
    measurable_snd.snd.fst.mul (hG.comp measurable_swap)
  calc
    _ = ∫⁻ theta, ∫⁻ rest, unweightedB spine choices full d epsilon rest
          (fun obs => obs.1 * G ((parameterProjectionB spine d rest, obs), theta))
          ∂selectedAngleMeasureB spine d ∂angularMeasure d := by
      apply lintegral_congr
      intro theta
      exact tailLaw (fun obs => G (obs, theta))
        (hG.comp (f := fun obs => (obs, theta)) (measurable_id.prodMk measurable_const))
    _ = _ := (lintegral_prod _
      (measurable_parameter_unweightedB spine choices full d epsilon hBody).aemeasurable).symm

/-- **The canonical observation induction on the extended co-spine**: one
choice of geometry for the whole co-spine, and the observation law with the
(9.23) restriction factor on the actual source. -/
private theorem exists_canonical_observationB (spine : CoSpineB tree) :
    ∀ (full : data.IsFull), ∃ (choices : ChoicesB spine) (orientations : OrientationsB spine),
      IncomingWitnessB spine choices orientations ∧
        CanonicalObservationB spine choices orientations full := by
  induction spine with
  | leaf data wf =>
      intro full
      refine ⟨PUnit.unit, PUnit.unit, True.intro, ?_⟩
      intro d _ epsilon _ _ W _
      simp only [parameterReaderB, parameterProjectionB, selectedFluxB, selectedAngleMeasureB,
        unweightedB, restrictionB, lintegral_dirac, one_mul, mul_one]
  | @kept data wf selection step free next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull _ wf selection full
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨choices, orientations, incoming, ?_⟩
      intro d hd epsilon he small W hW
      let A := Out data wf selection true
      let K := step.kernel full d epsilon
      let F : Definition73AllEdgeRealAssociatedVariables d A.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
        fun input => W (parameterReaderB next choices orientations freeFull d epsilon input.1,
          (selectedFluxB next d epsilon input.1, input.2)) * restrictionB next d epsilon input.1
      have hF : Measurable F := (hW.comp
        (((measurable_parameterReaderB next d choices orientations freeFull epsilon).comp
            measurable_fst).prodMk
          (((measurable_selectedFluxB next d epsilon).comp measurable_fst).prodMk
            measurable_snd))).mul ((measurable_restrictionB next d epsilon).comp measurable_fst)
      let G : ParametersB next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence) → ℝ≥0∞ :=
        fun input => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (Out data wf selection false).incidence epsilon) *
          ∫⁻ output, W (input.1, (input.2.1, output)) ∂K input.2.2
      have hG : Measurable G := measurable_step_observation_parameter _ K hW
      have joint := step.lintegral_joint_readback full (by omega) he F hF
      change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (∫⁻ state, W (parameterReaderB (.kept selection step free next) choices orientations
            full d epsilon state,
            (selectedFluxB (.kept selection step free next) d epsilon state, state)) *
            restrictionB (.kept selection step free next) d epsilon state
          ∂actualSource data wf d epsilon) = _ at joint
      rw [joint]
      have inner (state : Definition73AllEdgeRealAssociatedVariables d A.incidence) :
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (Out data wf selection false).incidence epsilon) *
            ∫⁻ output, F (state, output) ∂K state =
          G (parameterReaderB next choices orientations freeFull d epsilon state,
              (selectedFluxB next d epsilon state, state)) *
            restrictionB next d epsilon state := by
        have slice : Measurable (fun output : Definition73AllEdgeRealAssociatedVariables d
            data.incidence => W (parameterReaderB next choices orientations freeFull d epsilon
              state, (selectedFluxB next d epsilon state, output))) :=
          hW.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        dsimp only [F, G]
        rw [lintegral_mul_const _ slice]
        ring
      refine Eq.trans ?_ ((tailLaw d hd epsilon he small G hG).trans ?_)
      · congr 1
        exact lintegral_congr fun state => inner state
      · apply lintegral_congr
        intro theta
        change unweightedB next choices freeFull d epsilon theta
            (fun obs => obs.1 * G (parameterProjectionB next d theta, obs)) =
          unweightedB next choices freeFull d epsilon theta
            (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
                (Out data wf selection false).incidence epsilon) *
              ∫⁻ output, obs.1 * W (parameterProjectionB next d theta, (obs.1, output)) ∂K obs.2)
        congr 1
        funext obs
        dsimp only [G]
        have slice : Measurable (fun output : Definition73AllEdgeRealAssociatedVariables d
            data.incidence => W (parameterProjectionB next d theta, (obs.1, output))) :=
          hW.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        rw [lintegral_const_mul _ slice]
        ring
  | @thirtyThreeB data wf selection leaf free next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull _ wf selection full
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨choices, orientations, incoming, ?_⟩
      intro d hd epsilon he small W hW
      let A := Out data wf selection true
      let K := leaf.stepKernel full d epsilon
      let F : Definition73AllEdgeRealAssociatedVariables d A.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
        fun input => W (parameterReaderB next choices orientations freeFull d epsilon input.1,
          (selectedFluxB next d epsilon input.1, input.2)) * restrictionB next d epsilon input.1
      have hF : Measurable F := (hW.comp
        (((measurable_parameterReaderB next d choices orientations freeFull epsilon).comp
            measurable_fst).prodMk
          (((measurable_selectedFluxB next d epsilon).comp measurable_fst).prodMk
            measurable_snd))).mul ((measurable_restrictionB next d epsilon).comp measurable_fst)
      let G : ParametersB next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence) → ℝ≥0∞ :=
        fun input => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (Out data wf selection false).incidence epsilon) *
          ∫⁻ output, W (input.1, (input.2.1, output)) ∂K input.2.2
      have hG : Measurable G := measurable_step_observation_parameter _ K hW
      have joint := TwoSidedLeaf.lintegral_joint_readbackB leaf full hd he small.1 F hF
      have reorder : (∫⁻ state, W (parameterReaderB (.thirtyThreeB selection leaf free next)
            choices orientations full d epsilon state,
            (selectedFluxB (.thirtyThreeB selection leaf free next) d epsilon state, state)) *
            restrictionB (.thirtyThreeB selection leaf free next) d epsilon state
          ∂actualSource data wf d epsilon) =
          ∫⁻ output, F (freeReader data wf selection d output, output) *
            leaf.separationFactor d epsilon (leafReader data wf selection d output)
          ∂actualSource data wf d epsilon := by
        refine lintegral_congr fun state => ?_
        change W (parameterReaderB next choices orientations freeFull d epsilon
            (freeReader data wf selection d state),
            (selectedFluxB next d epsilon (freeReader data wf selection d state), state)) *
            (leaf.separationFactor d epsilon (leafReader data wf selection d state) *
              restrictionB next d epsilon (freeReader data wf selection d state)) = _
        dsimp only [F]
        ring
      rw [reorder, joint]
      have inner (state : Definition73AllEdgeRealAssociatedVariables d A.incidence) :
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (Out data wf selection false).incidence epsilon) *
            ∫⁻ output, F (state, output) ∂K state =
          G (parameterReaderB next choices orientations freeFull d epsilon state,
              (selectedFluxB next d epsilon state, state)) *
            restrictionB next d epsilon state := by
        have slice : Measurable (fun output : Definition73AllEdgeRealAssociatedVariables d
            data.incidence => W (parameterReaderB next choices orientations freeFull d epsilon
              state, (selectedFluxB next d epsilon state, output))) :=
          hW.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        dsimp only [F, G]
        rw [lintegral_mul_const _ slice]
        ring
      refine Eq.trans ?_ ((tailLaw d hd epsilon he small.2 G hG).trans ?_)
      · congr 1
        exact lintegral_congr fun state => inner state
      · apply lintegral_congr
        intro theta
        change unweightedB next choices freeFull d epsilon theta
            (fun obs => obs.1 * G (parameterProjectionB next d theta, obs)) =
          unweightedB next choices freeFull d epsilon theta
            (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
                (Out data wf selection false).incidence epsilon) *
              ∫⁻ output, obs.1 * W (parameterProjectionB next d theta, (obs.1, output)) ∂K obs.2)
        congr 1
        funext obs
        dsimp only [G]
        have slice : Measurable (fun output : Definition73AllEdgeRealAssociatedVariables d
            data.incidence => W (parameterProjectionB next d theta, (obs.1, output))) :=
          hW.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        rw [lintegral_const_mul _ slice]
        ring
  | @normalSelect source target deletion shape free next ih =>
      intro full
      let freeWF := generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let freeFull := generalCutOutput_free_isFull source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      obtain ⟨old, swapped, headIncoming, oneStep⟩ :=
        ActualSelectedAngularFreeReadback.exists_lintegral_original_eq_angular_joint deletion shape
          (canonicalSchedule deletion.sourceWellFormed)
          (canonicalSchedule deletion.targetWellFormed) (canonicalSchedule freeWF)
          (canonicalFamily deletion.sourceWellFormed)
          (canonicalFamily deletion.targetWellFormed) (canonicalFamily freeWF)
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨(old, choices), (swapped, orientations), ⟨headIncoming, incoming⟩, ?_⟩
      intro d hd epsilon he small W hW
      let A := Out source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true
      let mu := actualSource A freeWF d epsilon
      let current : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞ :=
        fun output => definition73IncomingFlux epsilon
          (output.2 deletion.site.atom,
            (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
              output.1)
      have hCurrent : Measurable current :=
        measurable_currentFlux source deletion.sourceWellFormed deletion.site.atom d epsilon
      let F : Definition73AllEdgeRealAssociatedVariables d A.incidence ×
          Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞ :=
        fun input => W
          ((ActualMixedParameterReader.oHeadParameterReader source deletion.sourceWellFormed
              deletion.site.atom swapped d input.2,
            parameterReaderB next choices orientations freeFull d epsilon input.1),
            (current input.2 * selectedFluxB next d epsilon input.1, input.2)) *
          restrictionB next d epsilon input.1
      have hF : Measurable F := (hW.comp
        ((((ActualMixedParameterReader.measurable_oHeadParameterReader source
            deletion.sourceWellFormed deletion.site.atom swapped d).comp measurable_snd).prodMk
          ((measurable_parameterReaderB next d choices orientations freeFull epsilon).comp
            measurable_fst)).prodMk
          (((hCurrent.comp measurable_snd).mul
            ((measurable_selectedFluxB next d epsilon).comp measurable_fst)).prodMk
            measurable_snd))).mul ((measurable_restrictionB next d epsilon).comp measurable_fst)
      have headRead (state : Definition73AllEdgeRealAssociatedVariables d A.incidence)
          (theta : AngularVariables d) :
          current (restore deletion old epsilon state theta) = flux deletion old state theta := by
        have clock : (restore deletion old epsilon state theta).2 deletion.site.atom =
            theta.1 := by
          simp only [restore, Function.update_self]
        dsimp only [current]
        rw [clock]
        exact ActualSelectedFreeSpineAngular.incomingWitness_normalSelect_flux
          deletion shape (.leaf A freeWF) (.leaf A freeWF) (.leaf A freeWF)
          (old, PUnit.unit) (swapped, PUnit.unit) ⟨headIncoming, True.intro⟩
          d he state theta
      have headParameter (state : Definition73AllEdgeRealAssociatedVariables d A.incidence)
          (theta : AngularVariables d) :
          ActualMixedParameterReader.oHeadParameterReader source deletion.sourceWellFormed
            deletion.site.atom swapped d (restore deletion old epsilon state theta) =
            (theta.1, (theta.2.2, 0)) :=
        ActualMixedParameterReader.oHeadParameterReader_restore deletion shape (.leaf A freeWF)
          (.leaf A freeWF) (old, PUnit.unit) (swapped, PUnit.unit) ⟨headIncoming, True.intro⟩
          d epsilon state theta
      let G : (ParametersB next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
          AngularVariables d → ℝ≥0∞ :=
        fun input => flux deletion old input.1.2.2 input.2 *
          W (((input.2.1, (input.2.2.2, 0)), input.1.1),
            (flux deletion old input.1.2.2 input.2 * input.1.2.1,
              restore deletion old epsilon input.1.2.2 input.2))
      have inputMeas : Measurable (fun input :
          (ParametersB next d × (ℝ≥0∞ ×
            Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
            AngularVariables d => (input.1.2.2, input.2)) :=
        measurable_fst.snd.snd.prodMk measurable_snd
      have hFlux := (measurable_flux deletion old).comp
        (f := fun input : (ParametersB next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
            AngularVariables d => (input.1.2.2, input.2)) inputMeas
      have hRestore := (measurable_restore deletion old epsilon).comp
        (f := fun input : (ParametersB next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
            AngularVariables d => (input.1.2.2, input.2)) inputMeas
      have hG : Measurable G := hFlux.mul (hW.comp
        (((measurable_snd.fst.prodMk
          (measurable_snd.snd.snd.prodMk measurable_const)).prodMk measurable_fst.fst).prodMk
          ((hFlux.mul measurable_fst.snd.fst).prodMk hRestore)))
      have hObserved : Measurable (fun input :
          Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d =>
          G ((parameterReaderB next choices orientations freeFull d epsilon input.1,
            (selectedFluxB next d epsilon input.1, input.1)), input.2) *
            restrictionB next d epsilon input.1) :=
        (hG.comp
          ((((measurable_parameterReaderB next d choices orientations freeFull epsilon).comp
            measurable_fst).prodMk
            (((measurable_selectedFluxB next d epsilon).comp measurable_fst).prodMk
              measurable_fst)).prodMk measurable_snd)).mul
          ((measurable_restrictionB next d epsilon).comp measurable_fst)
      have step := oneStep d (by omega) epsilon he F hF
      have stepObserved : (∫⁻ state,
          W (parameterReaderB (.normalSelect deletion shape free next) (old, choices)
            (swapped, orientations) full d epsilon state,
            (selectedFluxB (.normalSelect deletion shape free next) d epsilon state, state)) *
            restrictionB (.normalSelect deletion shape free next) d epsilon state
            ∂actualSource source deletion.sourceWellFormed d epsilon) =
          ENNReal.ofReal (epsilon ^ (d - 1)) * ∫⁻ state, ∫⁻ theta,
            G ((parameterReaderB next choices orientations freeFull d epsilon state,
              (selectedFluxB next d epsilon state, state)), theta) *
              restrictionB next d epsilon state
              ∂angularMeasure d ∂mu := by
        change (∫⁻ output, F (freeReader source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) d output, output)
          ∂actualSource source deletion.sourceWellFormed d epsilon) = _
        rw [actualSource, step]
        apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
        apply lintegral_congr
        intro state
        apply lintegral_congr
        intro theta
        dsimp only [F, G]
        rw [headRead state theta, headParameter state theta]
        ring
      rw [stepObserved, ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_original_mul_surfaceScalar deletion shape d he,
        lintegral_lintegral_swap hObserved.aemeasurable,
        prepend_selectedB next choices orientations freeFull d epsilon
          (tailLaw d hd epsilon he small) G hG]
      apply lintegral_congr
      intro pair
      change unweightedB next choices freeFull d epsilon pair.2
          (fun obs => obs.1 * G ((parameterProjectionB next d pair.2, obs), pair.1)) =
        unweightedB next choices freeFull d epsilon pair.2
          (fun obs => flux deletion old obs.2 pair.1 * obs.1 *
            W (((pair.1.1, (pair.1.2.2, 0)), parameterProjectionB next d pair.2),
              (flux deletion old obs.2 pair.1 * obs.1, restore deletion old epsilon obs.2 pair.1)))
      congr 1
      funext obs
      dsimp only [G]
      ring
  | @collisionSelect source path site kind shape free next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull source path (Finset.univ.erase site) full
      obtain ⟨geometry⟩ := Blocks.exists_collisionGeometry source path site full kind shape
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨(geometry, choices), orientations, incoming, ?_⟩
      intro d hd epsilon he small W hW
      let A := Out source path (Finset.univ.erase site) true
      let mu := actualSource A
        (generalCutOutputData_wellFormed source path (Finset.univ.erase site) true) d epsilon
      let F : Definition73AllEdgeRealAssociatedVariables d A.incidence ×
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.incidence) → ℝ≥0∞ :=
        fun input => W
          ((ActualMixedParameterReader.cHeadParameterReader source path site full kind shape
              geometry d epsilon input.2.2,
            parameterReaderB next choices orientations freeFull d epsilon input.1),
            (input.2.1 * selectedFluxB next d epsilon input.1, input.2.2)) *
          restrictionB next d epsilon input.1
      have hF : Measurable F := (hW.comp
        ((((ActualMixedParameterReader.measurable_cHeadParameterReader source path site full kind
            shape geometry d epsilon).comp measurable_snd.snd).prodMk
          ((measurable_parameterReaderB next d choices orientations freeFull epsilon).comp
            measurable_fst)).prodMk
          ((measurable_snd.fst.mul
            ((measurable_selectedFluxB next d epsilon).comp measurable_fst)).prodMk
            measurable_snd.snd))).mul
        ((measurable_restrictionB next d epsilon).comp measurable_fst)
      have headParameter (state : Definition73AllEdgeRealAssociatedVariables d A.incidence)
          (theta : AngularVariables d) :
          ActualMixedParameterReader.cHeadParameterReader source path site full kind shape
            geometry d epsilon
            (ActualNormalCStepAngular.restore source path site full kind shape geometry epsilon
              state theta) = (theta.1, (theta.2.2, (theta.2.1 : Velocity d))) :=
        ActualMixedParameterReader.cHeadParameterReader_restore source path site full kind shape
          geometry d he.ne' state theta
      let G : (ParametersB next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
          AngularVariables d → ℝ≥0∞ :=
        fun input => ActualNormalCStepAngular.flux source path site full kind shape geometry
            input.1.2.2 input.2 *
          W (((input.2.1, (input.2.2.2, (input.2.2.1 : Velocity d))), input.1.1),
            (ActualNormalCStepAngular.flux source path site full kind shape geometry
              input.1.2.2 input.2 * input.1.2.1,
              ActualNormalCStepAngular.restore source path site full kind shape geometry
                epsilon input.1.2.2 input.2))
      have inputMeas : Measurable (fun input :
          (ParametersB next d × (ℝ≥0∞ ×
            Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
            AngularVariables d => (input.1.2.2, input.2)) :=
        measurable_fst.snd.snd.prodMk measurable_snd
      have hFlux := (ActualNormalCStepAngular.measurable_flux source path site full kind shape
        geometry).comp
        (f := fun input : (ParametersB next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
            AngularVariables d => (input.1.2.2, input.2)) inputMeas
      have hRestore := (ActualNormalCStepAngular.measurable_restore source path site full kind
        shape geometry epsilon).comp
        (f := fun input : (ParametersB next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
            AngularVariables d => (input.1.2.2, input.2)) inputMeas
      have hG : Measurable G := hFlux.mul (hW.comp
        (((measurable_snd.fst.prodMk (measurable_snd.snd.snd.prodMk
          (measurable_subtype_coe.comp measurable_snd.snd.fst))).prodMk
            measurable_fst.fst).prodMk
          ((hFlux.mul measurable_fst.snd.fst).prodMk hRestore)))
      have step := ActualCFluxJointSource.lintegral_original_flux_joint_eq_angular_free
        source path site full kind shape geometry (canonicalSchedule path) (canonicalFamily path)
        (by omega) he hF
      have stepObserved : (∫⁻ state,
          W (parameterReaderB (.collisionSelect path site kind shape free next) (geometry, choices)
            orientations full d epsilon state,
            (selectedFluxB (.collisionSelect path site kind shape free next) d epsilon state,
              state)) *
            restrictionB (.collisionSelect path site kind shape free next) d epsilon state
            ∂actualSource source path d epsilon) =
          ENNReal.ofReal (epsilon ^ (d - 1)) * ∫⁻ theta, ∫⁻ state,
            G ((parameterReaderB next choices orientations freeFull d epsilon state,
              (selectedFluxB next d epsilon state, state)), theta) *
              restrictionB next d epsilon state ∂mu ∂angularMeasure d := by
        change (∫⁻ original, F (freeReader source path (Finset.univ.erase site) d original,
            (definition73IncomingFlux epsilon
              (original.2 site, (canonicalFamily path site).incomingPhasePair original.1),
              original)) ∂actualSource source path d epsilon) = _
        rw [actualSource, step]
        apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
        apply lintegral_congr
        intro theta
        apply lintegral_congr
        intro state
        dsimp only [F, G]
        rw [headParameter state theta]
        ring
      rw [stepObserved, ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_generalCut_mul_surfaceScalar source path
          (Finset.univ.erase site) shape d he,
        prepend_selectedB next choices orientations freeFull d epsilon
          (tailLaw d hd epsilon he small) G hG]
      apply lintegral_congr
      intro pair
      change unweightedB next choices freeFull d epsilon pair.2
          (fun obs => obs.1 * G ((parameterProjectionB next d pair.2, obs), pair.1)) =
        unweightedB next choices freeFull d epsilon pair.2
          (fun obs => ActualNormalCStepAngular.flux source path site full kind shape geometry
              obs.2 pair.1 * obs.1 *
            W (((pair.1.1, (pair.1.2.2, (pair.1.2.1 : Velocity d))),
                parameterProjectionB next d pair.2),
              (ActualNormalCStepAngular.flux source path site full kind shape geometry obs.2 pair.1 *
                obs.1,
                ActualNormalCStepAngular.restore source path site full kind shape geometry epsilon
                  obs.2 pair.1)))
      congr 1
      funext obs
      dsimp only [G]
      ring

/-- **(9.66) with the selected parameters and cross sections observed, on the
extended co-spine.** One choice of geometry precedes every analytic datum; in
every dimension at least two, for every positive epsilon below the Case 3
thresholds, and every schedule and presentation family of the original full
source, the normalized original law of `W (reader, selectedFlux, state)` times
the (9.23) restriction factor is the selected-angle integral of the extended
remaining operator of `B · W (projection, (B, state))`. -/
theorem exists_observationB (spine : CoSpineB tree) (full : data.IsFull) :
    ∃ (choices : ChoicesB spine) (orientations : OrientationsB spine),
      IncomingWitnessB spine choices orientations ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon → SmallB spine d epsilon →
      ∀ (schedule : data.incidence.Definition73AtomLinearization)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (W : ParametersB spine d ×
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞),
        Measurable W →
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
            (∫⁻ state, W (parameterReaderB spine choices orientations full d epsilon state,
                (selectedFluxB spine d epsilon state, state)) *
                restrictionB spine d epsilon state
              ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ theta, unweightedB spine choices full d epsilon theta
              (fun obs => obs.1 * W (parameterProjectionB spine d theta, obs))
            ∂selectedAngleMeasureB spine d := by
  obtain ⟨choices, orientations, incoming, law⟩ := exists_canonical_observationB spine full
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he small schedule presentations W hW
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    (canonicalSchedule wf) wf.linePathWellFormed presentations (canonicalFamily wf) epsilon]
  exact law d hd epsilon he small W hW

/-! ## The cross-section product -/

-- copy of the private freeReader_flux_product in MixedFixedRootCompositionReorderObservation
private theorem freeReader_flux_product (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (atoms : Finset (Out data wf selection true).incidence.Atom) :
    (∏ atom ∈ atoms, definition73IncomingFlux epsilon
      ((freeReader data wf selection d state).2 atom,
        (canonicalFamily (generalCutOutputData_wellFormed data wf selection true) atom).incomingPhasePair
          (freeReader data wf selection d state).1)) =
      ∏ atom ∈ atoms.map (P818.outputAtomEmbedding data wf selection true),
        definition73IncomingFlux epsilon
          (state.2 atom, (canonicalFamily wf atom).incomingPhasePair state.1) := by
  rw [Finset.prod_map]
  exact Finset.prod_congr rfl
    (fun atom _ => freeReader_incomingFlux data wf selection d epsilon state regular atom)

-- copy of the private freeReader_regular in MixedFixedRootCompositionReorderObservation
private theorem freeReader_regular (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, freeReader data wf selection d state ∈
      (canonicalFamily (generalCutOutputData_wellFormed data wf selection true)
        atom).definition73RegularContactStateSet epsilon :=
  ActualRawTerminalFreeDescent.freeReader_regularContact data wf selection d epsilon state
    (canonicalFamily wf) (canonicalFamily (generalCutOutputData_wellFormed data wf selection true))
    regular

-- copy of the private site_not_mem_freeMap in MixedFixedRootCompositionReorderObservation
private theorem site_not_mem_freeMap (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom)
    (atoms : Finset (Out data wf (Finset.univ.erase site) true).incidence.Atom) :
    site ∉ atoms.map (P818.outputAtomEmbedding data wf (Finset.univ.erase site) true) := by
  intro member
  obtain ⟨atom, _member, same⟩ := Finset.mem_map.mp member
  have included := of_decide_eq_true
    (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).property
  exact (Finset.mem_erase.mp included).1 same

/-- The recursive cross-section product of the extended co-spine is the
physical product of the canonical incoming fluxes over the selected atoms, on
a state in canonical regular contact. A `{33B}` node, like a kept node, adds
no factor. -/
theorem selectedFluxB_eq_original_product_of_regular (spine : CoSpineB tree) (d : ℕ)
    (epsilon : ℝ) :
    ∀ (state : Definition73AllEdgeRealAssociatedVariables d data.incidence),
      (∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) →
      selectedFluxB spine d epsilon state =
        ∏ atom ∈ selectedAtomsB spine, definition73IncomingFlux epsilon
          (state.2 atom, (canonicalFamily wf atom).incomingPhasePair state.1) := by
  induction spine with
  | leaf _ _ =>
      intro state _regular
      simp only [selectedFluxB, selectedAtomsB, Finset.prod_empty]
  | @kept data wf selection step free next ih =>
      intro state regular
      exact (ih _ (freeReader_regular data wf selection d epsilon state regular)).trans
        (freeReader_flux_product data wf selection d epsilon state regular (selectedAtomsB next))
  | @thirtyThreeB data wf selection leaf free next ih =>
      intro state regular
      exact (ih _ (freeReader_regular data wf selection d epsilon state regular)).trans
        (freeReader_flux_product data wf selection d epsilon state regular (selectedAtomsB next))
  | @normalSelect source target deletion shape free next ih =>
      intro state regular
      change definition73IncomingFlux epsilon
        (state.2 deletion.site.atom,
          (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair state.1) *
        selectedFluxB next d epsilon (freeReader _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d state) =
        ∏ atom ∈ insert deletion.site.atom ((selectedAtomsB next).map
          (P818.outputAtomEmbedding _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true)),
          definition73IncomingFlux epsilon
            (state.2 atom, (canonicalFamily deletion.sourceWellFormed atom).incomingPhasePair state.1)
      rw [Finset.prod_insert
        (site_not_mem_freeMap _ deletion.sourceWellFormed deletion.site.atom _)]
      apply congrArg (fun value : ℝ≥0∞ => definition73IncomingFlux epsilon
        (state.2 deletion.site.atom,
          (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
            state.1) * value)
      exact (ih _ (freeReader_regular _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d epsilon state regular)).trans
        (freeReader_flux_product _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d epsilon state regular (selectedAtomsB next))
  | @collisionSelect source path site kind shape free next ih =>
      intro state regular
      change definition73IncomingFlux epsilon
        (state.2 site, (canonicalFamily path site).incomingPhasePair state.1) *
        selectedFluxB next d epsilon (freeReader _ path (Finset.univ.erase site) d state) =
        ∏ atom ∈ insert site ((selectedAtomsB next).map
          (P818.outputAtomEmbedding _ path (Finset.univ.erase site) true)),
          definition73IncomingFlux epsilon
            (state.2 atom, (canonicalFamily path atom).incomingPhasePair state.1)
      rw [Finset.prod_insert (site_not_mem_freeMap _ path site _)]
      apply congrArg (fun value : ℝ≥0∞ => definition73IncomingFlux epsilon
        (state.2 site, (canonicalFamily path site).incomingPhasePair state.1) * value)
      exact (ih _ (freeReader_regular _ path (Finset.univ.erase site) d epsilon state regular)).trans
        (freeReader_flux_product _ path (Finset.univ.erase site) d epsilon state regular
          (selectedAtomsB next))

-- copy of the private incomingFlux_eq_of_presentation in
-- MixedFixedRootCompositionReorderObservation
private theorem incomingFlux_eq_of_presentation {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (first second : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73IncomingFlux epsilon (state.2 atom, first.incomingPhasePair state.1) =
      definition73IncomingFlux epsilon (state.2 atom, second.incomingPhasePair state.1) := by
  rcases direct_or_simultaneouslySwapped hpath first second with direct | swapped
  · rw [incomingPhasePair_eq_of_direct direct state.1]
  · rw [incomingPhasePair_eq_swap_of_simultaneouslySwapped swapped state.1]
    exact definition73IncomingFlux_branchSwap epsilon (state.2 atom, second.incomingPhasePair state.1)

/-- **The recursive cross-section product of the extended co-spine is the
physical product**, on a state in regular contact for every atom, for every
presentation family. -/
theorem fluxProductB (spine : CoSpineB tree) (d : ℕ) (epsilon : ℝ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    selectedFluxB spine d epsilon state =
      ∏ atom ∈ selectedAtomsB spine, definition73IncomingFlux epsilon
        (state.2 atom, (presentations atom).incomingPhasePair state.1) := by
  have canonicalRegular : ∀ atom,
      state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon := by
    intro atom
    rw [definition73RegularContactStateSet_eq_of_presentation wf.linePathWellFormed
      (canonicalFamily wf atom) (presentations atom) epsilon]
    exact regular atom
  rw [selectedFluxB_eq_original_product_of_regular spine d epsilon state canonicalRegular]
  exact Finset.prod_congr rfl (fun atom _ => incomingFlux_eq_of_presentation wf.linePathWellFormed
    (canonicalFamily wf atom) (presentations atom) epsilon state)

end

end Boltzmann.Molecule.MixedFixedRootComposition.ReorderB
