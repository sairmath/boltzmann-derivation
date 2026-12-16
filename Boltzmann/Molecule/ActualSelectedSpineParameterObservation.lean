module

public import Boltzmann.Molecule.ActualSelectedSpineParameterReader
public import Boltzmann.Molecule.ActualSelectedSpineFluxObservation

/-!
# The selected parameter tuple in the same actual flux observation

The complete selected time/partner tuple is observed together with the
actual selected-flux product and the full original raw state. The SAME
geometry is chosen before dimension, radius and test. Kept native kernels
remain state dependent and in order; selected nodes use the genuine
parent/free joint law, not a marginal or arbitrary-state readback.

Only the time/partner projection of the angles is observed. No normal
reader, universal normal-dependent test, unweighted support, or general
mixed-C terminal selection is asserted. The graph-complement corollary
is an integrated weighted identity with its surface scalar retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineParameterObservation

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualSelectedFreeSpineAngular ActualSelectedSpineFluxWeight
open ActualNativeKeptFreeReadback ActualSelectedAngularFreeReadback
open ActualNormalThreeAngularChart ActualSelectedSpineFluxObservation
open ActualSelectedSpineParameterReader
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

private theorem measurable_step_observation_parameter
    {X Y Theta : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Theta]
    (K : Kernel X Y) [IsSFiniteKernel K]
    {H : Theta × (ℝ≥0∞ × Y) → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun input : Theta × (ℝ≥0∞ × X) =>
      ∫⁻ output, H (input.1, (input.2.1, output)) ∂K input.2.2) := by
  let lifted : Kernel (Theta × (ℝ≥0∞ × X)) Y :=
    K.comap (fun input => input.2.2) measurable_snd.snd
  letI : IsSFiniteKernel lifted := by dsimp only [lifted]; infer_instance
  have hBody : Measurable (fun point : (Theta × (ℝ≥0∞ × X)) × Y =>
      H (point.1.1, (point.1.2.1, point.2))) :=
    hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
  simpa only [lifted, Kernel.comap_apply] using
    (hBody.lintegral_kernel_prod_right' (κ := lifted))

private theorem measurable_parameter_fluxTracePairing
    (mask : Mask spine) (choices : Choices mask) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ)
    {Theta : Type*} [MeasurableSpace Theta]
    {H : Theta × (Parameters mask d × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence)) → ℝ≥0∞}
    (hH : Measurable H) :
    Measurable (fun input : Theta × Angles mask d =>
      fluxTracePairing mask choices full d epsilon input.2
        (fun obs => H (input.1, (parameterProjection mask d input.2, obs)))) := by
  let body : (Theta × Parameters mask d) × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞ :=
    fun point => H (point.1.1, (point.1.2, point.2))
  have hBody : Measurable body :=
    hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have whole := measurable_fluxTracePairing_parameter mask d epsilon full choices hBody
  exact whole.comp
    (f := fun input : Theta × Angles mask d =>
      ((input.1, parameterProjection mask d input.2), input.2))
    ((measurable_fst.prodMk
      ((measurable_parameterProjection mask d).comp measurable_snd)).prodMk measurable_snd)

private theorem parameter_observation_prepend
    (mask : Mask spine) (choices : Choices mask) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ)
    (G : (Parameters mask d × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence)) ×
      AngularVariables d → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ head, ∫⁻ tail, fluxTracePairing mask choices full d epsilon tail
      (fun obs => G ((parameterProjection mask d tail, obs), head))
      ∂selectedAngleMeasure mask d ∂angularMeasure d) =
      ∫⁻ theta : AngularVariables d × Angles mask d,
        fluxTracePairing mask choices full d epsilon theta.2
          (fun obs => G ((parameterProjection mask d theta.2, obs), theta.1))
        ∂(angularMeasure d).prod (selectedAngleMeasure mask d) := by
  have hWhole : Measurable (fun input : AngularVariables d × Angles mask d =>
      fluxTracePairing mask choices full d epsilon input.2
        (fun obs => G ((parameterProjection mask d input.2, obs), input.1))) :=
    measurable_parameter_fluxTracePairing mask choices full d epsilon
      (hG.comp measurable_swap)
  exact (lintegral_prod _ hWhole.aemeasurable).symm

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

private theorem exists_canonical_parameter_observation (mask : Mask spine) :
    ∀ (full : data.IsFull), ∃ (choices : Choices mask) (orientations : Orientations mask),
      IncomingWitness mask choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ W : Parameters mask d × (ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞,
      Measurable W →
      (∫⁻ state, W (parameterReader mask orientations d state,
          (selectedFlux mask d epsilon state, state))
        ∂actualSource data wf d epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
          ∫⁻ theta, fluxTracePairing mask choices full d epsilon theta
            (fun obs => W (parameterProjection mask d theta, obs))
            ∂selectedAngleMeasure mask d := by
  induction mask with
  | @leaf data wf =>
      intro full
      refine ⟨PUnit.unit, PUnit.unit, True.intro, ?_⟩
      intro d _ epsilon _ W _
      change (∫⁻ state, W (PUnit.unit, (1, state)) ∂actualSource data wf d epsilon) =
        (1 : ℝ≥0∞) * ∫⁻ _theta : PUnit,
          (∫⁻ state, W (PUnit.unit, (1, state)) ∂actualSource data wf d epsilon)
          ∂Measure.dirac PUnit.unit
      simp only [one_mul, lintegral_dirac]
  | @normalKeep source target deletion shape free rest next ih =>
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
        fun input => W (parameterReader next orientations d input.1,
          (selectedFlux next d epsilon input.1, input.2))
      have hF : Measurable F := hW.comp
        (((measurable_parameterReader next d orientations).comp measurable_fst).prodMk
          (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk measurable_snd))
      calc
        _ = ∫⁻ state, ∫⁻ output, W (parameterReader next orientations d state,
              (selectedFlux next d epsilon state, output))
            ∂K state ∂actualSource A
              (generalCutOutputData_wellFormed source deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) true) d epsilon :=
          lintegral_normalStep_joint_readback deletion full d epsilon shape F hF
        _ = _ := tailLaw d hd epsilon he _ (measurable_step_observation_parameter K hW)
  | @normalSelect source target deletion shape free rest next ih =>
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
      have witness : IncomingWitness (.normalSelect deletion shape free rest next)
          (old, choices) (swapped, orientations) := ⟨headIncoming, incoming⟩
      refine ⟨(old, choices), (swapped, orientations), witness, ?_⟩
      intro d hd epsilon he W hW
      let c : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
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
          ((headParameterReader source deletion.sourceWellFormed deletion.site.atom swapped d
              input.2, parameterReader next orientations d input.1),
            (current input.2 * selectedFlux next d epsilon input.1, input.2))
      have hF : Measurable F := hW.comp
        ((((measurable_headParameterReader source deletion.sourceWellFormed
            deletion.site.atom swapped d).comp measurable_snd).prodMk
          ((measurable_parameterReader next d orientations).comp measurable_fst)).prodMk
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
        exact incomingWitness_normalSelect_flux deletion shape free rest next
          (old, choices) (swapped, orientations) witness d he state theta
      have headParameter (state : Definition73AllEdgeRealAssociatedVariables d A.incidence)
          (theta : AngularVariables d) :
          headParameterReader source deletion.sourceWellFormed deletion.site.atom swapped d
            (restore deletion old epsilon state theta) = (theta.1, theta.2.2) :=
        headParameterReader_restore deletion shape free rest next
          (old, choices) (swapped, orientations) witness d epsilon state theta
      let G : (Parameters next d × (ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence)) ×
          AngularVariables d → ℝ≥0∞ :=
        fun input => flux deletion old input.1.2.2 input.2 *
          W (((input.2.1, input.2.2.2), input.1.1),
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
        (((measurable_snd.fst.prodMk measurable_snd.snd.snd).prodMk measurable_fst.fst).prodMk
          ((hFlux.mul measurable_fst.snd.fst).prodMk hRestore)))
      have hObserved : Measurable (fun input :
          Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d =>
          G ((parameterReader next orientations d input.1,
            (selectedFlux next d epsilon input.1, input.1)), input.2)) :=
        hG.comp ((((measurable_parameterReader next d orientations).comp measurable_fst).prodMk
          (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk
            measurable_fst)).prodMk measurable_snd)
      have finite : c ^ selectedCount next ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      have tailIntegral (theta : AngularVariables d) :
          (∫⁻ state, G ((parameterReader next orientations d state,
              (selectedFlux next d epsilon state, state)), theta) ∂mu) =
            c ^ selectedCount next * ∫⁻ tail,
              fluxTracePairing next choices freeFull d epsilon tail
                (fun obs => G ((parameterProjection next d tail, obs), theta))
                ∂selectedAngleMeasure next d :=
        tailLaw d hd epsilon he (fun observed => G (observed, theta))
          (hG.comp (f := fun observed : Parameters next d × (ℝ≥0∞ ×
            Definition73AllEdgeRealAssociatedVariables d A.incidence) =>
            (observed, theta)) (measurable_id.prodMk measurable_const))
      calc
        _ = c * ∫⁻ state, ∫⁻ theta, flux deletion old state theta *
            F (state, restore deletion old epsilon state theta)
              ∂angularMeasure d ∂mu := oneStep d hd epsilon he F hF
        _ = c * ∫⁻ state, ∫⁻ theta,
            G ((parameterReader next orientations d state,
              (selectedFlux next d epsilon state, state)), theta)
              ∂angularMeasure d ∂mu := by
          apply congrArg (fun value : ℝ≥0∞ => c * value)
          apply lintegral_congr
          intro state
          apply lintegral_congr
          intro theta
          dsimp only [F, G]
          rw [headRead state theta, headParameter state theta]
        _ = c * ∫⁻ theta, ∫⁻ state,
            G ((parameterReader next orientations d state,
              (selectedFlux next d epsilon state, state)), theta) ∂mu ∂angularMeasure d :=
          congrArg (fun value : ℝ≥0∞ => c * value)
            (lintegral_lintegral_swap hObserved.aemeasurable)
        _ = c * ∫⁻ theta, c ^ selectedCount next * ∫⁻ tail,
            fluxTracePairing next choices freeFull d epsilon tail
              (fun obs => G ((parameterProjection next d tail, obs), theta))
              ∂selectedAngleMeasure next d ∂angularMeasure d :=
          congrArg (fun value : ℝ≥0∞ => c * value) (lintegral_congr tailIntegral)
        _ = c * (c ^ selectedCount next * ∫⁻ theta, ∫⁻ tail,
            fluxTracePairing next choices freeFull d epsilon tail
              (fun obs => G ((parameterProjection next d tail, obs), theta))
              ∂selectedAngleMeasure next d ∂angularMeasure d) := by
          rw [lintegral_const_mul' _ _ finite]
        _ = c ^ (selectedCount next + 1) *
            ∫⁻ theta, fluxTracePairing (.normalSelect deletion shape free rest next)
              (old, choices) full d epsilon theta
              (fun obs => W
                (parameterProjection (.normalSelect deletion shape free rest next) d theta, obs))
              ∂selectedAngleMeasure (.normalSelect deletion shape free rest next) d := by
          rw [← mul_assoc, ← pow_succ']
          apply congrArg (fun value : ℝ≥0∞ => c ^ (selectedCount next + 1) * value)
          exact parameter_observation_prepend next choices freeFull d epsilon G hG
  | @sameSideTwo source target deletion shape sameSide free rest next ih =>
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
        fun input => W (parameterReader next orientations d input.1,
          (selectedFlux next d epsilon input.1, input.2))
      have hF : Measurable F := hW.comp
        (((measurable_parameterReader next d orientations).comp measurable_fst).prodMk
          (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk measurable_snd))
      calc
        _ = ∫⁻ state, ∫⁻ output, W (parameterReader next orientations d state,
              (selectedFlux next d epsilon state, output))
            ∂K state ∂actualSource A
              (generalCutOutputData_wellFormed source deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) true) d epsilon :=
          lintegral_sameSideStep_joint_readback deletion full d epsilon shape sameSide F hF
        _ = _ := tailLaw d hd epsilon he _ (measurable_step_observation_parameter K hW)
  | @mixedTwo source target deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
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
        fun input => W (parameterReader next orientations d input.1,
          (selectedFlux next d epsilon input.1, input.2))
      have hF : Measurable F := hW.comp
        (((measurable_parameterReader next d orientations).comp measurable_fst).prodMk
          (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk measurable_snd))
      calc
        _ = ∫⁻ state, ∫⁻ output, W (parameterReader next orientations d state,
              (selectedFlux next d epsilon state, output))
            ∂K state ∂actualSource A
              (generalCutOutputData_wellFormed source deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) true) d epsilon :=
          lintegral_mixedStep_joint_readback deletion full d epsilon shape upper lower
            upperSide lowerSide upperFixed lowerFixed F hF
        _ = _ := tailLaw d hd epsilon he _ (measurable_step_observation_parameter K hW)

/-- Actual simultaneous observation of the selected time/partner tuple,
the incoming-flux product and complete original state. All tests use ONE
geometry witness, selected before every analytical parameter and test. -/
theorem exists_lintegral_original_eq_parameter_observation
    (mask : Mask spine) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (choices : Choices mask) (orientations : Orientations mask),
      IncomingWitness mask choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ W : Parameters mask d × (ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞,
      Measurable W →
      (∫⁻ state, W (parameterReader mask orientations d state,
          (selectedFlux mask d epsilon state, state))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
          ∫⁻ theta, fluxTracePairing mask choices full d epsilon theta
            (fun obs => W (parameterProjection mask d theta, obs))
            ∂selectedAngleMeasure mask d := by
  obtain ⟨choices, orientations, incoming, law⟩ :=
    exists_canonical_parameter_observation mask full
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he W hW
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    (canonicalSchedule wf) wf.linePathWellFormed presentations (canonicalFamily wf) epsilon]
  exact law d hd epsilon he W hW

/-- The parameter graph complement has zero SAME weighted observation.
This retains the original surface factor and proves no unweighted or
fixed-angle AE assertion. The full original test can be arbitrary ENNReal. -/
theorem exists_weighted_parameter_mismatch_zero (mask : Mask spine) (full : data.IsFull) :
    ∃ (choices : Choices mask) (orientations : Orientations mask),
      IncomingWitness mask choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
        (∫⁻ theta, fluxTracePairing mask choices full d epsilon theta
          (fun obs => if parameterReader mask orientations d obs.2 =
              parameterProjection mask d theta then 0 else Q obs.2)
          ∂selectedAngleMeasure mask d) = 0 := by
  obtain ⟨choices, orientations, incoming, law⟩ :=
    exists_canonical_parameter_observation mask full
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he Q hQ
  let W : Parameters mask d × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞ :=
    fun observed => if parameterReader mask orientations d observed.2.2 = observed.1
      then 0 else Q observed.2.2
  have hW : Measurable W := Measurable.ite
    (measurableSet_eq_fun
      ((measurable_parameterReader mask d orientations).comp measurable_snd.snd) measurable_fst)
    measurable_const (hQ.comp measurable_snd.snd)
  calc
    _ = ∫⁻ state, W (parameterReader mask orientations d state,
          (selectedFlux mask d epsilon state, state))
        ∂actualSource data wf d epsilon := (law d hd epsilon he W hW).symm
    _ = 0 := by simp only [W, ite_true, lintegral_zero]

end

end Boltzmann.Molecule.ActualSelectedSpineParameterObservation
