module

public import Boltzmann.Molecule.ActualMixedParameterReader
public import Boltzmann.Molecule.ActualMixedFluxObservation

/-!
# Actual mixed selected parameters in the same normalized flux observation

The actual parameter reader, selected physical flux product, and complete
original state are transported together through the existing mixed selection.
Geometric choices and O orientations precede all analytic parameters. Kept
native kernels retain their current free states and their own epsilon factors;
selected densities are neither cancelled nor moved to an unweighted law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedParameterObservation

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputNormalization
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedFluxWeight
open ActualNativeKeptFreeReadback ActualSelectedAngularFreeReadback
open ActualNormalThreeAngularChart ActualMixedFluxObservation ActualMixedParameterReader
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

private instance sFinite_actualSource (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) : SFinite (actualSource data wf d epsilon) :=
  (canonicalSchedule wf).sFinite_definition73ScheduledRegularJointMeasure
    (canonicalFamily wf) epsilon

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

private theorem measurable_parameter_normalizedFluxTracePairing
    (selection : Selection tree) (choices : Choices selection) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ)
    {Theta : Type*} [MeasurableSpace Theta]
    {H : Theta × (Parameters selection d × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence)) → ℝ≥0∞}
    (hH : Measurable H) :
    Measurable (fun input : Theta × Angles selection d =>
      normalizedFluxTracePairing selection choices full d epsilon input.2
        (fun obs => H (input.1, (parameterProjection selection d input.2, obs)))) := by
  let body : (Theta × Parameters selection d) × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞ :=
    fun point => H (point.1.1, (point.1.2, point.2))
  have hBody : Measurable body :=
    hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have whole := measurable_normalizedFluxTracePairing_parameter
    selection d epsilon full choices hBody
  exact whole.comp
    (f := fun input : Theta × Angles selection d =>
      ((input.1, parameterProjection selection d input.2), input.2))
    ((measurable_fst.prodMk
      ((measurable_parameterProjection selection d).comp measurable_snd)).prodMk measurable_snd)

private theorem kept_factor
    (source : MoleculeData) (wf : source.WellFormed)
    (cut : Finset source.incidence.Atom) (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon)
    (F : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf cut true).incidence → ℝ≥0∞) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
      (∫⁻ state, F state ∂actualSource (generalCutOutputData source wf cut true)
        (generalCutOutputData_wellFormed source wf cut true) d epsilon) =
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData source wf cut true).incidence epsilon) *
      (∫⁻ state, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData source wf cut false).incidence epsilon) * F state
        ∂actualSource (generalCutOutputData source wf cut true)
          (generalCutOutputData_wellFormed source wf cut true) d epsilon) := by
  have nonnegative : 0 ≤ definition73AssociatedEpsilonFactor d
      (generalCutOutputData source wf cut true).incidence epsilon := zpow_nonneg he.le _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul nonnegative,
    generalCutOutput_associatedEpsilonFactor_mul source wf cut d he.ne']

private theorem prepend_selected
    (selection : Selection tree) (choices : Choices selection)
    (orientations : Orientations selection) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (tailLaw : ∀ W : Parameters selection d × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞,
      Measurable W →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, W (parameterReader selection choices orientations full d epsilon state,
            (selectedFlux selection d epsilon state, state))
          ∂actualSource data wf d epsilon) =
          ∫⁻ theta, normalizedFluxTracePairing selection choices full d epsilon theta
            (fun obs => W (parameterProjection selection d theta, obs))
            ∂selectedAngleMeasure selection d)
    (G : (Parameters selection d × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence)) ×
      AngularVariables d → ℝ≥0∞) (hG : Measurable G) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ theta, ∫⁻ state,
        G ((parameterReader selection choices orientations full d epsilon state,
          (selectedFlux selection d epsilon state, state)), theta)
        ∂actualSource data wf d epsilon ∂angularMeasure d) =
      ∫⁻ pair, normalizedFluxTracePairing selection choices full d epsilon pair.2
        (fun obs => G ((parameterProjection selection d pair.2, obs), pair.1))
        ∂(angularMeasure d).prod (selectedAngleMeasure selection d) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ theta, ∫⁻ rest, normalizedFluxTracePairing selection choices full d epsilon rest
          (fun obs => G ((parameterProjection selection d rest, obs), theta))
          ∂selectedAngleMeasure selection d ∂angularMeasure d := by
      apply lintegral_congr
      intro theta
      exact tailLaw (fun obs => G (obs, theta))
        (hG.comp (f := fun obs => (obs, theta)) (measurable_id.prodMk measurable_const))
    _ = _ := (lintegral_prod _
      (measurable_parameter_normalizedFluxTracePairing selection choices full d epsilon
        (hG.comp measurable_swap)).aemeasurable).symm

private theorem exists_geometry
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ) : Nonempty (ActualMixedNormalAngularPrefix.CGeometry source site) := by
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

private theorem exists_canonical_parameter_observation (selection : Selection tree) :
    ∀ (full : data.IsFull), ∃ (choices : Choices selection) (orientations : Orientations selection),
      IncomingWitness selection choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ W : Parameters selection d × (ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞,
      Measurable W →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, W (parameterReader selection choices orientations full d epsilon state,
            (selectedFlux selection d epsilon state, state))
          ∂actualSource data wf d epsilon) =
          ∫⁻ theta, normalizedFluxTracePairing selection choices full d epsilon theta
            (fun obs => W (parameterProjection selection d theta, obs))
            ∂selectedAngleMeasure selection d := by
  induction selection with
  | leaf data wf =>
      intro full
      refine ⟨PUnit.unit, PUnit.unit, True.intro, ?_⟩
      intro d _ epsilon _ W _
      simp only [parameterReader, parameterProjection, selectedFlux, selectedAngleMeasure,
        normalizedFluxTracePairing, lintegral_dirac]
  | @normalKeep source target deletion shape free next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨choices, orientations, incoming, ?_⟩
      intro d hd epsilon he W hW
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let K := normalStepKernel deletion full shape d epsilon
      let F : Definition73AllEdgeRealAssociatedVariables d A.incidence ×
          Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞ :=
        fun input => W (parameterReader next choices orientations freeFull d epsilon input.1,
          (selectedFlux next d epsilon input.1, input.2))
      have hF : Measurable F := hW.comp
        (((measurable_parameterReader next d choices orientations freeFull epsilon).comp
            measurable_fst).prodMk
          (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk measurable_snd))
      have step := lintegral_normalStep_joint_readback deletion full d epsilon shape F hF
      change (∫⁻ state,
        W (parameterReader (.normalKeep deletion shape free next) choices orientations
          full d epsilon state,
          (selectedFlux (.normalKeep deletion shape free next) d epsilon state, state))
        ∂actualSource source deletion.sourceWellFormed d epsilon) = _ at step
      rw [step, kept_factor source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d he]
      exact tailLaw d hd epsilon he _ (measurable_step_observation_parameter _ K hW)
  | @normalSelect source target deletion shape free next ih =>
      intro full
      let freeWF := generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let freeFull := generalCutOutput_free_isFull source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      obtain ⟨old, swapped, headIncoming, oneStep⟩ :=
        exists_lintegral_original_eq_angular_joint deletion shape
          (canonicalSchedule deletion.sourceWellFormed)
          (canonicalSchedule deletion.targetWellFormed) (canonicalSchedule freeWF)
          (canonicalFamily deletion.sourceWellFormed)
          (canonicalFamily deletion.targetWellFormed) (canonicalFamily freeWF)
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      have witness : IncomingWitness (.normalSelect deletion shape free next)
          (old, choices) (swapped, orientations) := ⟨headIncoming, incoming⟩
      refine ⟨(old, choices), (swapped, orientations), witness, ?_⟩
      intro d hd epsilon he W hW
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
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
          ((oHeadParameterReader source deletion.sourceWellFormed deletion.site.atom swapped d
              input.2, parameterReader next choices orientations freeFull d epsilon input.1),
            (current input.2 * selectedFlux next d epsilon input.1, input.2))
      have hF : Measurable F := hW.comp
        ((((measurable_oHeadParameterReader source deletion.sourceWellFormed
            deletion.site.atom swapped d).comp measurable_snd).prodMk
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
          oHeadParameterReader source deletion.sourceWellFormed deletion.site.atom swapped d
            (restore deletion old epsilon state theta) = (theta.1, (theta.2.2, 0)) :=
        oHeadParameterReader_restore deletion shape free next
          (old, choices) (swapped, orientations) witness d epsilon state theta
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
      change (∫⁻ state,
        W (parameterReader (.normalSelect deletion shape free next) (old, choices)
          (swapped, orientations) full d epsilon state,
          (selectedFlux (.normalSelect deletion shape free next) d epsilon state, state))
          ∂actualSource source deletion.sourceWellFormed d epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ state, ∫⁻ theta, flux deletion old state theta *
            F (state, restore deletion old epsilon state theta)
              ∂angularMeasure d ∂mu at step
      have stepObserved : (∫⁻ state,
          W (parameterReader (.normalSelect deletion shape free next) (old, choices)
            (swapped, orientations) full d epsilon state,
            (selectedFlux (.normalSelect deletion shape free next) d epsilon state, state))
            ∂actualSource source deletion.sourceWellFormed d epsilon) =
          ENNReal.ofReal (epsilon ^ (d - 1)) * ∫⁻ state, ∫⁻ theta,
            G ((parameterReader next choices orientations freeFull d epsilon state,
              (selectedFlux next d epsilon state, state)), theta)
              ∂angularMeasure d ∂mu := by
        rw [step]
        apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
        apply lintegral_congr
        intro state
        apply lintegral_congr
        intro theta
        dsimp only [F, G]
        rw [headRead state theta, headParameter state theta]
      rw [stepObserved, ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_original_mul_surfaceScalar deletion shape d he,
        lintegral_lintegral_swap hObserved.aemeasurable]
      exact prepend_selected next choices orientations freeFull d epsilon
        (tailLaw d hd epsilon he) G hG
  | @sameSideTwo source target deletion shape sameSide free next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨choices, orientations, incoming, ?_⟩
      intro d hd epsilon he W hW
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let K := sameSideStepKernel deletion full shape sameSide d epsilon
      let F : Definition73AllEdgeRealAssociatedVariables d A.incidence ×
          Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞ :=
        fun input => W (parameterReader next choices orientations freeFull d epsilon input.1,
          (selectedFlux next d epsilon input.1, input.2))
      have hF : Measurable F := hW.comp
        (((measurable_parameterReader next d choices orientations freeFull epsilon).comp
            measurable_fst).prodMk
          (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk measurable_snd))
      have step := lintegral_sameSideStep_joint_readback deletion full d epsilon shape sameSide F hF
      change (∫⁻ state,
        W (parameterReader (.sameSideTwo deletion shape sameSide free next) choices orientations
          full d epsilon state,
          (selectedFlux (.sameSideTwo deletion shape sameSide free next) d epsilon state, state))
        ∂actualSource source deletion.sourceWellFormed d epsilon) = _ at step
      rw [step, kept_factor source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d he]
      exact tailLaw d hd epsilon he _ (measurable_step_observation_parameter _ K hW)
  | @mixedTwo source target deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨choices, orientations, incoming, ?_⟩
      intro d hd epsilon he W hW
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let K := mixedStepKernel deletion full shape upper lower upperSide lowerSide
        upperFixed lowerFixed d epsilon
      let F : Definition73AllEdgeRealAssociatedVariables d A.incidence ×
          Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞ :=
        fun input => W (parameterReader next choices orientations freeFull d epsilon input.1,
          (selectedFlux next d epsilon input.1, input.2))
      have hF : Measurable F := hW.comp
        (((measurable_parameterReader next d choices orientations freeFull epsilon).comp
            measurable_fst).prodMk
          (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk measurable_snd))
      have step := lintegral_mixedStep_joint_readback deletion full d epsilon shape upper lower
        upperSide lowerSide upperFixed lowerFixed F hF
      change (∫⁻ state,
        W (parameterReader (.mixedTwo deletion shape upper lower upperSide lowerSide
          upperFixed lowerFixed free next) choices orientations full d epsilon state,
          (selectedFlux (.mixedTwo deletion shape upper lower upperSide lowerSide
            upperFixed lowerFixed free next) d epsilon state, state))
          ∂actualSource source deletion.sourceWellFormed d epsilon) = _ at step
      rw [step, kept_factor source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d he]
      exact tailLaw d hd epsilon he _ (measurable_step_observation_parameter _ K hW)
  | @collisionKeep source path site kind shape free next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull source path (Finset.univ.erase site) full
      obtain ⟨geometry⟩ := exists_geometry source path site full kind shape
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨(geometry, choices), orientations, incoming, ?_⟩
      intro d hd epsilon he W hW
      let A := generalCutOutputData source path (Finset.univ.erase site) true
      let K := ActualNormalCRecoveredStep.stepKernel source path site full kind shape geometry d epsilon
      let F : Definition73AllEdgeRealAssociatedVariables d A.incidence ×
          Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞ :=
        fun input => W (parameterReader next choices orientations freeFull d epsilon input.1,
          (selectedFlux next d epsilon input.1, input.2))
      have hF : Measurable F := hW.comp
        (((measurable_parameterReader next d choices orientations freeFull epsilon).comp
            measurable_fst).prodMk
          (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk measurable_snd))
      have hQ : Measurable (fun state =>
          F (freeReader source path (Finset.univ.erase site) d state, state)) :=
        hF.comp ((measurable_freeReader source path (Finset.univ.erase site) d).prodMk measurable_id)
      have step := ActualNormalCRecoveredStep.lintegral_original_eq_free_step source path site
        full kind shape geometry (canonicalSchedule path) (canonicalFamily path) hd he hQ
      change (∫⁻ state,
        W (parameterReader (.collisionKeep path site kind shape free next) (geometry, choices)
          orientations full d epsilon state,
          (selectedFlux (.collisionKeep path site kind shape free next) d epsilon state, state))
        ∂actualSource source path d epsilon) = _ at step
      have fiber (state : Definition73AllEdgeRealAssociatedVariables d A.incidence) :=
        ActualKeptCFreeReadback.lintegral_stepKernel_joint_readback source path site
          full kind shape geometry d epsilon state F
      rw [step]
      simp_rw [fiber]
      rw [kept_factor source path (Finset.univ.erase site) d he]
      exact tailLaw d hd epsilon he _ (measurable_step_observation_parameter _ K hW)
  | @collisionSelect source path site kind shape free next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull source path (Finset.univ.erase site) full
      obtain ⟨geometry⟩ := exists_geometry source path site full kind shape
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨(geometry, choices), orientations, incoming, ?_⟩
      intro d hd epsilon he W hW
      let A := generalCutOutputData source path (Finset.univ.erase site) true
      let mu := actualSource A
        (generalCutOutputData_wellFormed source path (Finset.univ.erase site) true) d epsilon
      let F : Definition73AllEdgeRealAssociatedVariables d A.incidence ×
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.incidence) → ℝ≥0∞ :=
        fun input => W
          ((cHeadParameterReader source path site full kind shape geometry d epsilon input.2.2,
            parameterReader next choices orientations freeFull d epsilon input.1),
            (input.2.1 * selectedFlux next d epsilon input.1, input.2.2))
      have hF : Measurable F := hW.comp
        ((((measurable_cHeadParameterReader source path site full kind shape geometry d epsilon).comp
            measurable_snd.snd).prodMk
          ((measurable_parameterReader next d choices orientations freeFull epsilon).comp
            measurable_fst)).prodMk
          ((measurable_snd.fst.mul
            ((measurable_selectedFlux next d epsilon).comp measurable_fst)).prodMk measurable_snd.snd))
      have headParameter (state : Definition73AllEdgeRealAssociatedVariables d A.incidence)
          (theta : AngularVariables d) :
          cHeadParameterReader source path site full kind shape geometry d epsilon
            (ActualNormalCStepAngular.restore source path site full kind shape geometry epsilon
              state theta) = (theta.1, (theta.2.2, (theta.2.1 : Velocity d))) :=
        cHeadParameterReader_restore source path site full kind shape geometry d he.ne' state theta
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
      have hFlux := (ActualNormalCStepAngular.measurable_flux source path site full kind shape geometry).comp
        (f := fun input : (Parameters next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
            AngularVariables d => (input.1.2.2, input.2)) inputMeas
      have hRestore := (ActualNormalCStepAngular.measurable_restore source path site full kind shape
        geometry epsilon).comp
        (f := fun input : (Parameters next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
            AngularVariables d => (input.1.2.2, input.2)) inputMeas
      have hG : Measurable G := hFlux.mul (hW.comp
        (((measurable_snd.fst.prodMk (measurable_snd.snd.snd.prodMk
          (measurable_subtype_coe.comp measurable_snd.snd.fst))).prodMk measurable_fst.fst).prodMk
          ((hFlux.mul measurable_fst.snd.fst).prodMk hRestore)))
      have step := ActualCFluxJointSource.lintegral_original_flux_joint_eq_angular_free
        source path site full kind shape geometry (canonicalSchedule path) (canonicalFamily path)
        hd he hF
      change (∫⁻ state,
        W (parameterReader (.collisionSelect path site kind shape free next) (geometry, choices)
          orientations full d epsilon state,
          (selectedFlux (.collisionSelect path site kind shape free next) d epsilon state, state))
          ∂actualSource source path d epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) * ∫⁻ theta, ∫⁻ state,
          ActualNormalCStepAngular.flux source path site full kind shape geometry state theta *
            F (state, (ActualNormalCStepAngular.flux source path site full kind shape geometry
              state theta, ActualNormalCStepAngular.restore source path site full kind shape
                geometry epsilon state theta)) ∂mu ∂angularMeasure d at step
      have stepObserved : (∫⁻ state,
          W (parameterReader (.collisionSelect path site kind shape free next) (geometry, choices)
            orientations full d epsilon state,
            (selectedFlux (.collisionSelect path site kind shape free next) d epsilon state, state))
            ∂actualSource source path d epsilon) =
          ENNReal.ofReal (epsilon ^ (d - 1)) * ∫⁻ theta, ∫⁻ state,
            G ((parameterReader next choices orientations freeFull d epsilon state,
              (selectedFlux next d epsilon state, state)), theta) ∂mu ∂angularMeasure d := by
        rw [step]
        apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
        apply lintegral_congr
        intro theta
        apply lintegral_congr
        intro state
        dsimp only [F, G]
        rw [headParameter state theta]
      rw [stepObserved, ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_generalCut_mul_surfaceScalar source path
          (Finset.univ.erase site) shape d he]
      exact prepend_selected next choices orientations freeFull d epsilon
        (tailLaw d hd epsilon he) G hG

/-- The SAME normalized mixed selected word jointly observes its literal
parameters, selected flux product and complete original state. Choices,
orientations and their witness are constructed before all analytic data;
the original schedule and presentations remain arbitrary. -/
theorem exists_lintegral_original_eq_parameter_observation
    (selection : Selection tree) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (choices : Choices selection) (orientations : Orientations selection),
      IncomingWitness selection choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ W : Parameters selection d × (ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞,
      Measurable W →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, W (parameterReader selection choices orientations full d epsilon state,
            (selectedFlux selection d epsilon state, state))
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ theta, normalizedFluxTracePairing selection choices full d epsilon theta
            (fun obs => W (parameterProjection selection d theta, obs))
            ∂selectedAngleMeasure selection d := by
  obtain ⟨choices, orientations, incoming, law⟩ :=
    exists_canonical_parameter_observation selection full
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he W hW
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    (canonicalSchedule wf) wf.linePathWellFormed presentations (canonicalFamily wf) epsilon]
  exact law d hd epsilon he W hW

end

end Boltzmann.Molecule.ActualMixedParameterObservation
