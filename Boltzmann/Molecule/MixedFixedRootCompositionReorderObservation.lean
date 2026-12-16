module

public import Boltzmann.Molecule.MixedFixedRootCompositionReorderStatement
public import Boltzmann.Molecule.ActualKeptCFreeReadback
public import Boltzmann.Molecule.ActualRawTerminalFreeDescent
public import Boltzmann.Molecule.ActualSelectedAngularFreeReadback
public import Boltzmann.Molecule.ActualSelectedFreeSpineAngular
public import Boltzmann.Molecule.ActualCFluxJointSource
public import Boltzmann.Molecule.ComponentRestrictionContactCovariance
public import Boltzmann.Molecule.Definition814GeneralCutRegularContactSupport
public import Boltzmann.Molecule.Definition814GeneralCutRegularKernelReconstruction

/-!
# The (9.66) reordering, file 4: free readback and the observation induction

Locked arXiv:2408.07818v3, Definition 8.12 (the free output of a cut and the
copied boundary of its fixed output), Proposition 8.14 at one co-step, and
the joint deferral (9.66) with the cross sections `B_{N{3}}` of (9.5),
(9.65) (printed pp. 76, 87–88).

**Free readback at every kept leaf.**  Every kept leaf kernel of a co-spine
(`KeptStep.kernel`, six kinds) is the identity on the complete free state
times a native law of the fixed output, mapped by the Definition 8.12
recovery: the existing native id/product kernels for the four existing kinds,
`recoveredStepKernel` for the two new kinds (`twoC`, `isolated`). In every
case the literal whole-cut free reader returns the supplied free state on
every fiber (`KeptStep.ae_kernel_freeReader`), so a downstream observation of
the free state is read inside the kept kernel at the SAME current state
(`KeptStep.lintegral_joint_readback`).

**The observation induction** (`exists_observation`, the interface's
`ObservationStatement`).  One choice of geometry (the old free edge and the
incoming orientation at each selected O leaf, the top-first or bottom-last
geometry at each selected C leaf) precedes the dimension, `ε`, the schedule,
the presentations and the test. For every measurable joint test `W` of the
selected parameters, the recursive cross-section product and the complete
original state, the normalized original law of
`W (reader, selectedFlux, state)` equals the selected-angle integral of the
remaining operator `unweighted` applied to `B · W (projection, (B, state))`.
The selected nodes use the existing one-step angular laws
(`exists_lintegral_original_eq_angular_joint` for O,
`ActualCFluxJointSource.lintegral_original_flux_joint_eq_angular_free` for C),
the existing head readers (`oHeadParameterReader_restore`,
`cHeadParameterReader_restore`, `incomingWitness_normalSelect_flux`) and the
existing surface-scalar cancellations; the kept nodes use the joint readback.

**The cross-section product** (`fluxProduct`, `FluxProductStatement`).  On a
state in regular contact for every atom, the recursive product is the
physical product of the canonical incoming fluxes over the selected atoms,
for every presentation family.

Nonclaims: no kernel is reordered and no mass identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNativeKeptFreeReadback GeneralCutRawStateRecovery
open scoped ENNReal ProbabilityTheory

noncomputable section

/-! ## Free readback at every kept leaf -/

/-- The recovered native leaf kernel of the two new kinds retains its free
input on every fiber. -/
theorem ae_recoveredStepKernel_freeReader (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull) (d : ℕ)
    (native : Kernel
      (Definition73FixedPhaseConfiguration d (generalCutOutputData data wf selection false).incidence)
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection false).incidence))
    [IsSFiniteKernel native]
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) :
    ∀ᵐ output ∂recoveredStepKernel data wf selection full d native state,
      freeReader data wf selection d output = state := by
  have bad : MeasurableSet {output : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      ¬ freeReader data wf selection d output = state} :=
    (measurableSet_eq_fun (measurable_freeReader data wf selection d) measurable_const).compl
  unfold recoveredStepKernel
  rw [ae_iff, Kernel.map_apply' _ (measurable_recoverOriginalCutPair data wf selection d) state bad,
    Kernel.id_prod_apply' _ state
      (bad.preimage (measurable_recoverOriginalCutPair data wf selection d))]
  have empty : (Prod.mk state) ⁻¹' ((recoverOriginalCutPair data wf selection d) ⁻¹'
      {output | ¬ freeReader data wf selection d output = state}) = ∅ := by
    ext fixed
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      freeReader_recover_of_full data wf selection d full, not_true_eq_false]
  rw [empty, measure_empty]

/-- **Every kept leaf kernel retains its complete free input**, for all six
kinds and every supplied free state. -/
theorem KeptStep.ae_kernel_freeReader {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) :
    ∀ᵐ output ∂step.kernel full d epsilon state, freeReader data wf selection d output = state := by
  cases step with
  | normalThree deletion shape =>
      exact ae_normalStepKernel_freeReader deletion full d epsilon shape state
  | sameSideTwo deletion shape sameSide =>
      exact ae_sameSideStepKernel_freeReader deletion full d epsilon shape sameSide state
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed =>
      exact ae_mixedStepKernel_freeReader deletion full d epsilon shape upper lower upperSide
        lowerSide upperFixed lowerFixed state
  | normalC site kind shape geometry =>
      exact ActualKeptCFreeReadback.ae_stepKernel_freeReader data wf site full kind shape geometry
        d epsilon state
  | twoC site kind shape side sideShape =>
      exact ae_recoveredStepKernel_freeReader data wf _ full d _ state
  | isolated selection unaffected =>
      exact ae_recoveredStepKernel_freeReader data wf selection full d _ state

/-- **The joint readback at one kept leaf**: the normalized original source
of an observation of the parent state AND its free reader equals the free
output's normalized source of the leaf's normalized kernel integral, with the
SAME current free state in place of the reader. -/
theorem KeptStep.lintegral_joint_readback {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection)
    (full : data.IsFull) {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (F : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection true).incidence ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hF : Measurable F) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ output, F (freeReader data wf selection d output, output)
          ∂actualSource data wf d epsilon) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData data wf selection true).incidence epsilon) *
        ∫⁻ state, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (generalCutOutputData data wf selection false).incidence epsilon) *
          ∫⁻ output, F (state, output) ∂step.kernel full d epsilon state
          ∂actualSource (generalCutOutputData data wf selection true)
            (generalCutOutputData_wellFormed data wf selection true) d epsilon := by
  have observed : Measurable (fun output : Definition73AllEdgeRealAssociatedVariables d
      data.incidence => F (freeReader data wf selection d output, output)) :=
    hF.comp ((measurable_freeReader data wf selection d).prodMk measurable_id)
  rw [keptStepLaw_all step full d hd epsilon he _ observed]
  congr 1
  apply lintegral_congr
  intro state
  congr 1
  apply lintegral_congr_ae
  filter_upwards [step.ae_kernel_freeReader full d epsilon state] with output readback
  rw [readback]

end

end Boltzmann.Molecule.MixedFixedRootComposition

namespace Boltzmann.Molecule.MixedFixedRootComposition.Reorder

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularChart ActualNativeKeptFreeReadback
open RawIncidence.Definition73AtomBranchPresentation
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

private instance sFinite_actualSource (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) : SFinite (actualSource data wf d epsilon) :=
  (canonicalSchedule wf).sFinite_definition73ScheduledRegularJointMeasure
    (canonicalFamily wf) epsilon

/-! ## Joint measurability of the remaining operator -/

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

private theorem measurable_selected_observation_parameter
    {X Y A Theta : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace Theta]
    {f : X × A → ℝ≥0∞} {r : X × A → Y}
    (hf : Measurable f) (hr : Measurable r)
    {H : Theta × (ℝ≥0∞ × Y) → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun point : (Theta × A) × (ℝ≥0∞ × X) =>
      H (point.1.1, (f (point.2.2, point.1.2) * point.2.1,
          r (point.2.2, point.1.2)))) := by
  have inputMeas : Measurable (fun point : (Theta × A) × (ℝ≥0∞ × X) =>
      (point.2.2, point.1.2)) := measurable_snd.snd.prodMk measurable_fst.snd
  exact hH.comp (measurable_fst.fst.prodMk
    (((hf.comp inputMeas).mul measurable_snd.fst).prodMk (hr.comp inputMeas)))

/-- Joint measurability of the remaining operator in an external parameter
and the selected angles. -/
private theorem measurable_unweighted_parameter (spine : CoSpine tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices spine)
      {Theta : Type*} [MeasurableSpace Theta]
      {H : Theta × (ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞},
      Measurable H →
      Measurable (fun input : Theta × Angles spine d =>
        unweighted spine choices full d epsilon input.2 (fun obs => H (input.1, obs))) := by
  induction spine with
  | @leaf data wf =>
      intro full choices Theta _ H hH
      have body : Measurable (fun point : Theta ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence =>
          H (point.1, (1, point.2))) :=
        hH.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      exact measurable_const.mul
        ((body.lintegral_prod_right' (ν := actualSource data wf d epsilon)).comp measurable_fst)
  | @kept data wf selection step free next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ wf selection full) choices
        (measurable_step_observation_parameter _ (step.kernel full d epsilon) hH)
  | normalSelect deletion shape free next ih =>
      intro full choices Theta _ H hH
      have hBody := measurable_selected_observation_parameter
        (measurable_flux deletion choices.1) (measurable_restore deletion choices.1 epsilon) hH
      have tailMeas := ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 hBody
      exact tailMeas.comp
        (f := fun input : Theta × (AngularVariables d × Angles next d) =>
          ((input.1, input.2.1), input.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  | collisionSelect path site kind shape free next ih =>
      intro full choices Theta _ H hH
      have hBody := measurable_selected_observation_parameter
        (ActualNormalCStepAngular.measurable_flux _ path site full kind shape choices.1)
        (ActualNormalCStepAngular.measurable_restore _ path site full kind shape choices.1 epsilon)
        hH
      have tailMeas := ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        choices.2 hBody
      exact tailMeas.comp
        (f := fun input : Theta × (AngularVariables d × Angles next d) =>
          ((input.1, input.2.1), input.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

/-- The same, with the test reading the parameter projection of the angles. -/
private theorem measurable_parameter_unweighted (spine : CoSpine tree) (choices : Choices spine)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    {Theta : Type*} [MeasurableSpace Theta]
    {H : Theta × (Parameters spine d × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence)) → ℝ≥0∞}
    (hH : Measurable H) :
    Measurable (fun input : Theta × Angles spine d =>
      unweighted spine choices full d epsilon input.2
        (fun obs => H (input.1, (parameterProjection spine d input.2, obs)))) := by
  let body : (Theta × Parameters spine d) × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞ :=
    fun point => H (point.1.1, (point.1.2, point.2))
  have hBody : Measurable body :=
    hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have whole := measurable_unweighted_parameter spine d epsilon full choices hBody
  exact whole.comp
    (f := fun input : Theta × Angles spine d =>
      ((input.1, parameterProjection spine d input.2), input.2))
    ((measurable_fst.prodMk
      ((measurable_parameterProjection spine d).comp measurable_snd)).prodMk measurable_snd)

/-! ## The observation induction -/

/-- The canonical observation law of a co-spine (actual source). -/
private def CanonicalObservation (spine : CoSpine tree) (choices : Choices spine)
    (orientations : Orientations spine) (full : data.IsFull) : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
    ∀ W : Parameters spine d × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞,
    Measurable W →
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, W (parameterReader spine choices orientations full d epsilon state,
          (selectedFlux spine d epsilon state, state))
        ∂actualSource data wf d epsilon) =
      ∫⁻ theta, unweighted spine choices full d epsilon theta
          (fun obs => obs.1 * W (parameterProjection spine d theta, obs))
        ∂selectedAngleMeasure spine d

/-- Prepending one selected angle to a canonical observation law. -/
private theorem prepend_selected (spine : CoSpine tree) (choices : Choices spine)
    (orientations : Orientations spine) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (tailLaw : ∀ W : Parameters spine d × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞,
      Measurable W →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, W (parameterReader spine choices orientations full d epsilon state,
            (selectedFlux spine d epsilon state, state))
          ∂actualSource data wf d epsilon) =
        ∫⁻ theta, unweighted spine choices full d epsilon theta
            (fun obs => obs.1 * W (parameterProjection spine d theta, obs))
          ∂selectedAngleMeasure spine d)
    (G : (Parameters spine d × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence)) ×
      AngularVariables d → ℝ≥0∞) (hG : Measurable G) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ theta, ∫⁻ state,
        G ((parameterReader spine choices orientations full d epsilon state,
          (selectedFlux spine d epsilon state, state)), theta)
        ∂actualSource data wf d epsilon ∂angularMeasure d) =
      ∫⁻ pair, unweighted spine choices full d epsilon pair.2
          (fun obs => obs.1 * G ((parameterProjection spine d pair.2, obs), pair.1))
        ∂(angularMeasure d).prod (selectedAngleMeasure spine d) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hBody : Measurable (fun point : AngularVariables d × (Parameters spine d × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence)) =>
      point.2.2.1 * G (point.2, point.1)) :=
    measurable_snd.snd.fst.mul (hG.comp measurable_swap)
  calc
    _ = ∫⁻ theta, ∫⁻ rest, unweighted spine choices full d epsilon rest
          (fun obs => obs.1 * G ((parameterProjection spine d rest, obs), theta))
          ∂selectedAngleMeasure spine d ∂angularMeasure d := by
      apply lintegral_congr
      intro theta
      exact tailLaw (fun obs => G (obs, theta))
        (hG.comp (f := fun obs => (obs, theta)) (measurable_id.prodMk measurable_const))
    _ = _ := (lintegral_prod _
      (measurable_parameter_unweighted spine choices full d epsilon hBody).aemeasurable).symm

private theorem exists_collisionGeometry
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (Out source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    Nonempty (ActualMixedNormalAngularPrefix.CGeometry source site) := by
  obtain ⟨_port, schedule, _fixed, _unique, oriented⟩ :=
    ActualNormalCNativeFactory.exists_extreme_native_source source wf site full kind shape
      (canonicalFamily wf)
  rcases oriented with top | bottom
  · exact ⟨Sum.inl ⟨schedule, top.2.1⟩⟩
  · exact ⟨Sum.inr ⟨schedule, bottom.2.1⟩⟩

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

/-- **The canonical observation induction**: one choice of geometry for the
whole co-spine, and the observation law on the actual source. -/
private theorem exists_canonical_observation (spine : CoSpine tree) :
    ∀ (full : data.IsFull), ∃ (choices : Choices spine) (orientations : Orientations spine),
      IncomingWitness spine choices orientations ∧
        CanonicalObservation spine choices orientations full := by
  induction spine with
  | leaf data wf =>
      intro full
      refine ⟨PUnit.unit, PUnit.unit, True.intro, ?_⟩
      intro d _ epsilon _ W _
      simp only [parameterReader, parameterProjection, selectedFlux, selectedAngleMeasure,
        unweighted, lintegral_dirac, one_mul]
  | @kept data wf selection step free next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull _ wf selection full
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨choices, orientations, incoming, ?_⟩
      intro d hd epsilon he W hW
      let A := Out data wf selection true
      let K := step.kernel full d epsilon
      let F : Definition73AllEdgeRealAssociatedVariables d A.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
        fun input => W (parameterReader next choices orientations freeFull d epsilon input.1,
          (selectedFlux next d epsilon input.1, input.2))
      have hF : Measurable F := hW.comp
        (((measurable_parameterReader next d choices orientations freeFull epsilon).comp
            measurable_fst).prodMk
          (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk measurable_snd))
      let G : Parameters next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence) → ℝ≥0∞ :=
        fun input => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (Out data wf selection false).incidence epsilon) *
          ∫⁻ output, W (input.1, (input.2.1, output)) ∂K input.2.2
      have hG : Measurable G := measurable_step_observation_parameter _ K hW
      have joint := step.lintegral_joint_readback full hd he F hF
      change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (∫⁻ state, W (parameterReader (.kept selection step free next) choices orientations
            full d epsilon state,
            (selectedFlux (.kept selection step free next) d epsilon state, state))
          ∂actualSource data wf d epsilon) = _ at joint
      rw [joint]
      refine (tailLaw d hd epsilon he G hG).trans ?_
      apply lintegral_congr
      intro theta
      change unweighted next choices freeFull d epsilon theta
          (fun obs => obs.1 * G (parameterProjection next d theta, obs)) =
        unweighted next choices freeFull d epsilon theta
          (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (Out data wf selection false).incidence epsilon) *
            ∫⁻ output, obs.1 * W (parameterProjection next d theta, (obs.1, output)) ∂K obs.2)
      congr 1
      funext obs
      dsimp only [G]
      have slice : Measurable (fun output : Definition73AllEdgeRealAssociatedVariables d
          data.incidence => W (parameterProjection next d theta, (obs.1, output))) :=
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
      intro d hd epsilon he W hW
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
            parameterReader next choices orientations freeFull d epsilon input.1),
            (current input.2 * selectedFlux next d epsilon input.1, input.2))
      have hF : Measurable F := hW.comp
        ((((ActualMixedParameterReader.measurable_oHeadParameterReader source
            deletion.sourceWellFormed deletion.site.atom swapped d).comp measurable_snd).prodMk
          ((measurable_parameterReader next d choices orientations freeFull epsilon).comp
            measurable_fst)).prodMk
          (((hCurrent.comp measurable_snd).mul
            ((measurable_selectedFlux next d epsilon).comp measurable_fst)).prodMk measurable_snd))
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
      let G : (Parameters next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
          AngularVariables d → ℝ≥0∞ :=
        fun input => flux deletion old input.1.2.2 input.2 *
          W (((input.2.1, (input.2.2.2, 0)), input.1.1),
            (flux deletion old input.1.2.2 input.2 * input.1.2.1,
              restore deletion old epsilon input.1.2.2 input.2))
      have inputMeas : Measurable (fun input :
          (Parameters next d × (ℝ≥0∞ ×
            Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
            AngularVariables d => (input.1.2.2, input.2)) :=
        measurable_fst.snd.snd.prodMk measurable_snd
      have hFlux := (measurable_flux deletion old).comp
        (f := fun input : (Parameters next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
            AngularVariables d => (input.1.2.2, input.2)) inputMeas
      have hRestore := (measurable_restore deletion old epsilon).comp
        (f := fun input : (Parameters next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
            AngularVariables d => (input.1.2.2, input.2)) inputMeas
      have hG : Measurable G := hFlux.mul (hW.comp
        (((measurable_snd.fst.prodMk
          (measurable_snd.snd.snd.prodMk measurable_const)).prodMk measurable_fst.fst).prodMk
          ((hFlux.mul measurable_fst.snd.fst).prodMk hRestore)))
      have hObserved : Measurable (fun input :
          Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d =>
          G ((parameterReader next choices orientations freeFull d epsilon input.1,
            (selectedFlux next d epsilon input.1, input.1)), input.2)) :=
        hG.comp
          ((((measurable_parameterReader next d choices orientations freeFull epsilon).comp
            measurable_fst).prodMk
            (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk
              measurable_fst)).prodMk measurable_snd)
      have step := oneStep d hd epsilon he F hF
      have stepObserved : (∫⁻ state,
          W (parameterReader (.normalSelect deletion shape free next) (old, choices)
            (swapped, orientations) full d epsilon state,
            (selectedFlux (.normalSelect deletion shape free next) d epsilon state, state))
            ∂actualSource source deletion.sourceWellFormed d epsilon) =
          ENNReal.ofReal (epsilon ^ (d - 1)) * ∫⁻ state, ∫⁻ theta,
            G ((parameterReader next choices orientations freeFull d epsilon state,
              (selectedFlux next d epsilon state, state)), theta)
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
      rw [stepObserved, ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_original_mul_surfaceScalar deletion shape d he,
        lintegral_lintegral_swap hObserved.aemeasurable,
        prepend_selected next choices orientations freeFull d epsilon (tailLaw d hd epsilon he) G hG]
      apply lintegral_congr
      intro pair
      change unweighted next choices freeFull d epsilon pair.2
          (fun obs => obs.1 * G ((parameterProjection next d pair.2, obs), pair.1)) =
        unweighted next choices freeFull d epsilon pair.2
          (fun obs => flux deletion old obs.2 pair.1 * obs.1 *
            W (((pair.1.1, (pair.1.2.2, 0)), parameterProjection next d pair.2),
              (flux deletion old obs.2 pair.1 * obs.1, restore deletion old epsilon obs.2 pair.1)))
      congr 1
      funext obs
      dsimp only [G]
      ring
  | @collisionSelect source path site kind shape free next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull source path (Finset.univ.erase site) full
      obtain ⟨geometry⟩ := exists_collisionGeometry source path site full kind shape
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨(geometry, choices), orientations, incoming, ?_⟩
      intro d hd epsilon he W hW
      let A := Out source path (Finset.univ.erase site) true
      let mu := actualSource A
        (generalCutOutputData_wellFormed source path (Finset.univ.erase site) true) d epsilon
      let F : Definition73AllEdgeRealAssociatedVariables d A.incidence ×
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.incidence) → ℝ≥0∞ :=
        fun input => W
          ((ActualMixedParameterReader.cHeadParameterReader source path site full kind shape
              geometry d epsilon input.2.2,
            parameterReader next choices orientations freeFull d epsilon input.1),
            (input.2.1 * selectedFlux next d epsilon input.1, input.2.2))
      have hF : Measurable F := hW.comp
        ((((ActualMixedParameterReader.measurable_cHeadParameterReader source path site full kind
            shape geometry d epsilon).comp measurable_snd.snd).prodMk
          ((measurable_parameterReader next d choices orientations freeFull epsilon).comp
            measurable_fst)).prodMk
          ((measurable_snd.fst.mul
            ((measurable_selectedFlux next d epsilon).comp measurable_fst)).prodMk
            measurable_snd.snd))
      have headParameter (state : Definition73AllEdgeRealAssociatedVariables d A.incidence)
          (theta : AngularVariables d) :
          ActualMixedParameterReader.cHeadParameterReader source path site full kind shape
            geometry d epsilon
            (ActualNormalCStepAngular.restore source path site full kind shape geometry epsilon
              state theta) = (theta.1, (theta.2.2, (theta.2.1 : Velocity d))) :=
        ActualMixedParameterReader.cHeadParameterReader_restore source path site full kind shape
          geometry d he.ne' state theta
      let G : (Parameters next d × (ℝ≥0∞ ×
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
          (Parameters next d × (ℝ≥0∞ ×
            Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
            AngularVariables d => (input.1.2.2, input.2)) :=
        measurable_fst.snd.snd.prodMk measurable_snd
      have hFlux := (ActualNormalCStepAngular.measurable_flux source path site full kind shape
        geometry).comp
        (f := fun input : (Parameters next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
            AngularVariables d => (input.1.2.2, input.2)) inputMeas
      have hRestore := (ActualNormalCStepAngular.measurable_restore source path site full kind
        shape geometry epsilon).comp
        (f := fun input : (Parameters next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
            AngularVariables d => (input.1.2.2, input.2)) inputMeas
      have hG : Measurable G := hFlux.mul (hW.comp
        (((measurable_snd.fst.prodMk (measurable_snd.snd.snd.prodMk
          (measurable_subtype_coe.comp measurable_snd.snd.fst))).prodMk
            measurable_fst.fst).prodMk
          ((hFlux.mul measurable_fst.snd.fst).prodMk hRestore)))
      have step := ActualCFluxJointSource.lintegral_original_flux_joint_eq_angular_free
        source path site full kind shape geometry (canonicalSchedule path) (canonicalFamily path)
        hd he hF
      have stepObserved : (∫⁻ state,
          W (parameterReader (.collisionSelect path site kind shape free next) (geometry, choices)
            orientations full d epsilon state,
            (selectedFlux (.collisionSelect path site kind shape free next) d epsilon state, state))
            ∂actualSource source path d epsilon) =
          ENNReal.ofReal (epsilon ^ (d - 1)) * ∫⁻ theta, ∫⁻ state,
            G ((parameterReader next choices orientations freeFull d epsilon state,
              (selectedFlux next d epsilon state, state)), theta) ∂mu ∂angularMeasure d := by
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
      rw [stepObserved, ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_generalCut_mul_surfaceScalar source path
          (Finset.univ.erase site) shape d he,
        prepend_selected next choices orientations freeFull d epsilon (tailLaw d hd epsilon he) G hG]
      apply lintegral_congr
      intro pair
      change unweighted next choices freeFull d epsilon pair.2
          (fun obs => obs.1 * G ((parameterProjection next d pair.2, obs), pair.1)) =
        unweighted next choices freeFull d epsilon pair.2
          (fun obs => ActualNormalCStepAngular.flux source path site full kind shape geometry
              obs.2 pair.1 * obs.1 *
            W (((pair.1.1, (pair.1.2.2, (pair.1.2.1 : Velocity d))),
                parameterProjection next d pair.2),
              (ActualNormalCStepAngular.flux source path site full kind shape geometry obs.2 pair.1 *
                obs.1,
                ActualNormalCStepAngular.restore source path site full kind shape geometry epsilon
                  obs.2 pair.1)))
      congr 1
      funext obs
      dsimp only [G]
      ring

/-- **(9.66) with the selected parameters and cross sections observed**
(`ObservationStatement`): one choice of geometry before every analytic datum,
and every schedule and presentation family of the original full source. -/
theorem exists_observation : ObservationStatement := by
  intro data wf tree spine full
  obtain ⟨choices, orientations, incoming, law⟩ := exists_canonical_observation spine full
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he schedule presentations W hW
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    (canonicalSchedule wf) wf.linePathWellFormed presentations (canonicalFamily wf) epsilon]
  exact law d hd epsilon he W hW

/-! ## The cross-section product -/

/-- The canonical incoming flux of a free-output atom, read from the free
reader of an original regular state, is the original canonical incoming flux
at the decoded original atom. -/
theorem freeReader_incomingFlux (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (atom : (Out data wf selection true).incidence.Atom) :
    definition73IncomingFlux epsilon
      ((freeReader data wf selection d state).2 atom,
        (canonicalFamily (generalCutOutputData_wellFormed data wf selection true) atom).incomingPhasePair
          (freeReader data wf selection d state).1) =
      definition73IncomingFlux epsilon
        (state.2 (P818.outputAtomEmbedding data wf selection true atom),
          (canonicalFamily wf (P818.outputAtomEmbedding data wf selection true atom)).incomingPhasePair
            state.1) := by
  let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
    wf.parentAcyclic selection (canonicalFamily wf)
  let wholeState := generalCutOriginalState wf.linePathWellFormed
    wf.parentAcyclic selection state
  let restriction := generalCutOutputRealization data wf selection true
  have pulled := restriction.definition73IncomingFlux_pullback
    (canonicalFamily (generalCutOutputData_wellFormed data wf selection true) atom)
    (whole (restriction.atomEquiv.symm atom).val) wholeState epsilon
  have original := generalCutOriginal_incomingFlux wf.linePathWellFormed wf.parentAcyclic
    selection (canonicalFamily wf) epsilon state
    (originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed selection d
      (canonicalFamily wf) epsilon state regular)
    (generalCutOutputAtomEquiv data wf selection true atom).val
  exact pulled.trans original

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

private theorem site_not_mem_freeMap (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom)
    (atoms : Finset (Out data wf (Finset.univ.erase site) true).incidence.Atom) :
    site ∉ atoms.map (P818.outputAtomEmbedding data wf (Finset.univ.erase site) true) := by
  intro member
  obtain ⟨atom, _member, same⟩ := Finset.mem_map.mp member
  have included := of_decide_eq_true
    (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).property
  exact (Finset.mem_erase.mp included).1 same

/-- The recursive cross-section product is the physical product of the
canonical incoming fluxes over the selected atoms, on a state in canonical
regular contact. -/
theorem selectedFlux_eq_original_product_of_regular (spine : CoSpine tree) (d : ℕ)
    (epsilon : ℝ) :
    ∀ (state : Definition73AllEdgeRealAssociatedVariables d data.incidence),
      (∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) →
      selectedFlux spine d epsilon state =
        ∏ atom ∈ selectedAtoms spine, definition73IncomingFlux epsilon
          (state.2 atom, (canonicalFamily wf atom).incomingPhasePair state.1) := by
  induction spine with
  | leaf _ _ =>
      intro state _regular
      simp only [selectedFlux, selectedAtoms, Finset.prod_empty]
  | @kept data wf selection step free next ih =>
      intro state regular
      exact (ih _ (freeReader_regular data wf selection d epsilon state regular)).trans
        (freeReader_flux_product data wf selection d epsilon state regular (selectedAtoms next))
  | @normalSelect source target deletion shape free next ih =>
      intro state regular
      change definition73IncomingFlux epsilon
        (state.2 deletion.site.atom,
          (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair state.1) *
        selectedFlux next d epsilon (freeReader _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d state) =
        ∏ atom ∈ insert deletion.site.atom ((selectedAtoms next).map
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
          (Finset.univ.erase deletion.site.atom) d epsilon state regular (selectedAtoms next))
  | @collisionSelect source path site kind shape free next ih =>
      intro state regular
      change definition73IncomingFlux epsilon
        (state.2 site, (canonicalFamily path site).incomingPhasePair state.1) *
        selectedFlux next d epsilon (freeReader _ path (Finset.univ.erase site) d state) =
        ∏ atom ∈ insert site ((selectedAtoms next).map
          (P818.outputAtomEmbedding _ path (Finset.univ.erase site) true)),
          definition73IncomingFlux epsilon
            (state.2 atom, (canonicalFamily path atom).incomingPhasePair state.1)
      rw [Finset.prod_insert (site_not_mem_freeMap _ path site _)]
      apply congrArg (fun value : ℝ≥0∞ => definition73IncomingFlux epsilon
        (state.2 site, (canonicalFamily path site).incomingPhasePair state.1) * value)
      exact (ih _ (freeReader_regular _ path (Finset.univ.erase site) d epsilon state regular)).trans
        (freeReader_flux_product _ path (Finset.univ.erase site) d epsilon state regular
          (selectedAtoms next))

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

/-- **The recursive cross-section product is the physical product**
(`FluxProductStatement`), for every presentation family. -/
theorem fluxProduct : FluxProductStatement := by
  intro data wf tree spine d epsilon presentations state regular
  have canonicalRegular : ∀ atom,
      state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon := by
    intro atom
    rw [definition73RegularContactStateSet_eq_of_presentation wf.linePathWellFormed
      (canonicalFamily wf atom) (presentations atom) epsilon]
    exact regular atom
  rw [selectedFlux_eq_original_product_of_regular spine d epsilon state canonicalRegular]
  exact Finset.prod_congr rfl (fun atom _ => incomingFlux_eq_of_presentation wf.linePathWellFormed
    (canonicalFamily wf atom) (presentations atom) epsilon state)

end

end Boltzmann.Molecule.MixedFixedRootComposition.Reorder
