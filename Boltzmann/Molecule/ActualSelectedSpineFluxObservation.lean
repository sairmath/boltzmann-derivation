module

public import Boltzmann.Molecule.ActualSelectedSpineFluxWeight

/-!
# The actual selected-flux observation through a finite native spine

The observable keeps a scalar product together with the COMPLETE current
raw state. Selected nodes use the same incoming witness and actual joint
source law; kept nodes retain their state-dependent native kernel in order.
The resulting identity observes the literal current-state selectedFlux,
not an assumed trace-matching variable. The selected surface scalar stays
outside throughout. No normalization, fixed-angular AE assertion, or
identification with the final printed B_N presentation is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineFluxObservation

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualSelectedFreeSpineAngular ActualSelectedSpineFluxWeight
open ActualNativeKeptFreeReadback ActualSelectedAngularFreeReadback
open ActualNormalThreeAngularChart
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

private instance sFinite_actualSource (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) : SFinite (actualSource data wf d epsilon) :=
  (canonicalSchedule wf).sFinite_definition73ScheduledRegularJointMeasure
    (canonicalFamily wf) epsilon

/-- The scalar in the observable is the product of the selected angular
fluxes already traversed by this recursion. Kept operators do not alter it. -/
def fluxTracePairing {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine)
    (choices : Choices mask) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (theta : Angles mask d)
    (W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    ℝ≥0∞ :=
  match mask with
  | .leaf data wf => ∫⁻ state, W (1, state) ∂actualSource data wf d epsilon
  | .normalKeep deletion shape _free _rest next =>
      fluxTracePairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun obs => ∫⁻ output, W (obs.1, output)
          ∂normalStepKernel deletion full shape d epsilon obs.2)
  | .normalSelect deletion _shape _free _rest next =>
      fluxTracePairing next choices.2
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta.2
        (fun obs => flux deletion choices.1 obs.2 theta.1 *
          W (flux deletion choices.1 obs.2 theta.1 * obs.1,
            restore deletion choices.1 epsilon obs.2 theta.1))
  | .sameSideTwo deletion shape sameSide _free _rest next =>
      fluxTracePairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun obs => ∫⁻ output, W (obs.1, output)
          ∂sameSideStepKernel deletion full shape sameSide d epsilon obs.2)
  | .mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      _free _rest next =>
      fluxTracePairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun obs => ∫⁻ output, W (obs.1, output)
          ∂mixedStepKernel deletion full shape upper lower upperSide lowerSide
            upperFixed lowerFixed d epsilon obs.2)

/-- Integrate only the independent selected angular variables. -/
def angularFluxTracePairing (mask : Mask spine) (choices : Choices mask)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    ℝ≥0∞ :=
  ∫⁻ theta, fluxTracePairing mask choices full d epsilon theta W
    ∂selectedAngleMeasure mask d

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

private theorem measurable_step_observation
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsSFiniteKernel K]
    {W : ℝ≥0∞ × Y → ℝ≥0∞} (hW : Measurable W) :
    Measurable (fun obs : ℝ≥0∞ × X => ∫⁻ output, W (obs.1, output) ∂K obs.2) := by
  have lifted := measurable_step_observation_parameter K
    (Theta := Unit) (hW.comp measurable_snd)
  exact lifted.comp (f := fun obs : ℝ≥0∞ × X => ((), obs))
    (measurable_const.prodMk measurable_id)

/-- Joint test measurability is propagated through the same dependent
native kernels, with the observed product retained as a parameter. -/
theorem measurable_fluxTracePairing_parameter (mask : Mask spine) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices mask)
      {Theta : Type*} [MeasurableSpace Theta]
      {H : Theta × (ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞},
      Measurable H →
      Measurable (fun input : Theta × Angles mask d =>
        fluxTracePairing mask choices full d epsilon input.2
          (fun obs => H (input.1, obs))) := by
  induction mask with
  | @leaf data wf =>
      intro full choices Theta _ H hH
      have body : Measurable (fun point : Theta ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence =>
          H (point.1, (1, point.2))) :=
        hH.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      exact (body.lintegral_prod_right' (ν := actualSource data wf d epsilon)).comp
        measurable_fst
  | normalKeep deletion shape free rest next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices
        (measurable_step_observation_parameter (normalStepKernel deletion full shape d epsilon) hH)
  | @normalSelect source target deletion shape free rest next ih =>
      intro full choices Theta _ H hH
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let freeFull := generalCutOutput_free_isFull source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      let body : (Theta × AngularVariables d) ×
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence) → ℝ≥0∞ :=
        fun point => flux deletion choices.1 point.2.2 point.1.2 *
          H (point.1.1, (flux deletion choices.1 point.2.2 point.1.2 * point.2.1,
            restore deletion choices.1 epsilon point.2.2 point.1.2))
      have inputMeas : Measurable (fun point : (Theta × AngularVariables d) ×
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence) =>
          (point.2.2, point.1.2)) := measurable_snd.snd.prodMk measurable_fst.snd
      have hRead := (measurable_restore deletion choices.1 epsilon).comp
        (f := fun point : (Theta × AngularVariables d) ×
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence) =>
          (point.2.2, point.1.2)) inputMeas
      have hFlux := (measurable_flux deletion choices.1).comp
        (f := fun point : (Theta × AngularVariables d) ×
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence) =>
          (point.2.2, point.1.2)) inputMeas
      have hBody : Measurable body :=
        hFlux.mul (hH.comp (measurable_fst.fst.prodMk
          ((hFlux.mul measurable_snd.fst).prodMk hRead)))
      have tailMeas := ih freeFull choices.2 hBody
      exact tailMeas.comp
        (f := fun input : Theta × (AngularVariables d × Angles next d) =>
          ((input.1, input.2.1), input.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices
        (measurable_step_observation_parameter
          (sameSideStepKernel deletion full shape sameSide d epsilon) hH)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices
        (measurable_step_observation_parameter
          (mixedStepKernel deletion full shape upper lower upperSide lowerSide
            upperFixed lowerFixed d epsilon) hH)

private theorem angularFluxTracePairing_prepend
    (mask : Mask spine) (choices : Choices mask) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ)
    (G : (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence) ×
      AngularVariables d → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ theta, angularFluxTracePairing mask choices full d epsilon
      (fun obs => G (obs, theta)) ∂angularMeasure d) =
      ∫⁻ theta : AngularVariables d × Angles mask d,
        fluxTracePairing mask choices full d epsilon theta.2
          (fun obs => G (obs, theta.1))
        ∂(angularMeasure d).prod (selectedAngleMeasure mask d) := by
  have hWhole : Measurable (fun input : AngularVariables d × Angles mask d =>
      fluxTracePairing mask choices full d epsilon input.2
        (fun obs => G (obs, input.1))) :=
    measurable_fluxTracePairing_parameter mask d epsilon full choices
      (hG.comp measurable_swap)
  rw [lintegral_prod _ hWhole.aemeasurable]
  rfl

/-- Forgetting the product is exactly the previously defined pairing, even
before integrating angles. No equality or support premise is needed. -/
theorem fluxTracePairing_wholeQ (mask : Mask spine) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices mask) (theta : Angles mask d)
      (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      fluxTracePairing mask choices full d epsilon theta (fun obs => Q obs.2) =
        selectedPairing mask choices full d epsilon theta Q := by
  induction mask with
  | leaf data wf => intros; rfl
  | normalKeep deletion shape free rest next ih =>
      intro full choices theta Q
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta
        (fun state => ∫⁻ output, Q output ∂normalStepKernel deletion full shape d epsilon state)
  | normalSelect deletion shape free rest next ih =>
      intro full choices theta Q
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2
        (fun state => flux deletion choices.1 state theta.1 *
          Q (restore deletion choices.1 epsilon state theta.1))
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro full choices theta Q
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta
        (fun state => ∫⁻ output, Q output
          ∂sameSideStepKernel deletion full shape sameSide d epsilon state)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro full choices theta Q
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta
        (fun state => ∫⁻ output, Q output
          ∂mixedStepKernel deletion full shape upper lower upperSide lowerSide
            upperFixed lowerFixed d epsilon state)

theorem angularFluxTracePairing_wholeQ (mask : Mask spine) (choices : Choices mask)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    angularFluxTracePairing mask choices full d epsilon (fun obs => Q obs.2) =
      angularPairing mask choices full d epsilon Q := by
  exact lintegral_congr (fun theta => fluxTracePairing_wholeQ mask d epsilon full choices theta Q)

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

private theorem exists_canonical_observation (mask : Mask spine) :
    ∀ (full : data.IsFull), ∃ (choices : Choices mask) (orientations : Orientations mask),
      IncomingWitness mask choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable W →
      (∫⁻ state, W (selectedFlux mask d epsilon state, state)
        ∂actualSource data wf d epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
          angularFluxTracePairing mask choices full d epsilon W := by
  induction mask with
  | @leaf data wf =>
      intro full
      refine ⟨PUnit.unit, PUnit.unit, True.intro, ?_⟩
      intro d _ epsilon _ W _
      change (∫⁻ state, W (1, state) ∂actualSource data wf d epsilon) =
        (1 : ℝ≥0∞) * ∫⁻ _theta : PUnit,
          (∫⁻ state, W (1, state) ∂actualSource data wf d epsilon)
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
        fun input => W (selectedFlux next d epsilon input.1, input.2)
      have hF : Measurable F := hW.comp
        (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk measurable_snd)
      calc
        _ = ∫⁻ state, ∫⁻ output, W (selectedFlux next d epsilon state, output)
            ∂K state ∂actualSource A
              (generalCutOutputData_wellFormed source deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) true) d epsilon :=
          lintegral_normalStep_joint_readback deletion full d epsilon shape F hF
        _ = _ := tailLaw d hd epsilon he _ (measurable_step_observation K hW)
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
        fun input => W (current input.2 * selectedFlux next d epsilon input.1, input.2)
      have hF : Measurable F := hW.comp
        (((hCurrent.comp measurable_snd).mul
          ((measurable_selectedFlux next d epsilon).comp measurable_fst)).prodMk measurable_snd)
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
      let G : (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence) ×
          AngularVariables d → ℝ≥0∞ :=
        fun input => flux deletion old input.1.2 input.2 *
          W (flux deletion old input.1.2 input.2 * input.1.1,
            restore deletion old epsilon input.1.2 input.2)
      have inputMeas : Measurable (fun input :
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence) ×
            AngularVariables d => (input.1.2, input.2)) :=
        measurable_fst.snd.prodMk measurable_snd
      have hFlux := (measurable_flux deletion old).comp
        (f := fun input :
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence) ×
            AngularVariables d => (input.1.2, input.2)) inputMeas
      have hRestore := (measurable_restore deletion old epsilon).comp
        (f := fun input :
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence) ×
            AngularVariables d => (input.1.2, input.2)) inputMeas
      have hG : Measurable G :=
        hFlux.mul (hW.comp ((hFlux.mul measurable_fst.fst).prodMk hRestore))
      have hObserved : Measurable (fun input :
          Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d =>
          G ((selectedFlux next d epsilon input.1, input.1), input.2)) :=
        hG.comp ((((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk
          measurable_fst).prodMk measurable_snd)
      have finite : c ^ selectedCount next ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      have tailIntegral (theta : AngularVariables d) :
          (∫⁻ state, G ((selectedFlux next d epsilon state, state), theta) ∂mu) =
            c ^ selectedCount next * angularFluxTracePairing next choices freeFull d epsilon
              (fun obs => G (obs, theta)) :=
        tailLaw d hd epsilon he (fun obs => G (obs, theta))
          (hG.comp (f := fun obs : ℝ≥0∞ ×
            Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            (obs, theta)) (measurable_id.prodMk measurable_const))
      calc
        _ = c * ∫⁻ state, ∫⁻ theta, flux deletion old state theta *
            F (state, restore deletion old epsilon state theta)
              ∂angularMeasure d ∂mu := oneStep d hd epsilon he F hF
        _ = c * ∫⁻ state, ∫⁻ theta,
            G ((selectedFlux next d epsilon state, state), theta)
              ∂angularMeasure d ∂mu := by
          apply congrArg (fun value : ℝ≥0∞ => c * value)
          apply lintegral_congr
          intro state
          apply lintegral_congr
          intro theta
          dsimp only [F, G]
          rw [headRead state theta]
        _ = c * ∫⁻ theta, ∫⁻ state,
            G ((selectedFlux next d epsilon state, state), theta) ∂mu ∂angularMeasure d :=
          congrArg (fun value : ℝ≥0∞ => c * value)
            (lintegral_lintegral_swap hObserved.aemeasurable)
        _ = c * ∫⁻ theta, c ^ selectedCount next *
            angularFluxTracePairing next choices freeFull d epsilon (fun obs => G (obs, theta))
              ∂angularMeasure d :=
          congrArg (fun value : ℝ≥0∞ => c * value) (lintegral_congr tailIntegral)
        _ = c * (c ^ selectedCount next * ∫⁻ theta,
            angularFluxTracePairing next choices freeFull d epsilon (fun obs => G (obs, theta))
              ∂angularMeasure d) := by
          rw [lintegral_const_mul' _ _ finite]
        _ = c ^ (selectedCount next + 1) *
            angularFluxTracePairing (.normalSelect deletion shape free rest next)
              (old, choices) full d epsilon W := by
          rw [← mul_assoc, ← pow_succ']
          apply congrArg (fun value : ℝ≥0∞ => c ^ (selectedCount next + 1) * value)
          exact angularFluxTracePairing_prepend next choices freeFull d epsilon G hG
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
        fun input => W (selectedFlux next d epsilon input.1, input.2)
      have hF : Measurable F := hW.comp
        (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk measurable_snd)
      calc
        _ = ∫⁻ state, ∫⁻ output, W (selectedFlux next d epsilon state, output)
            ∂K state ∂actualSource A
              (generalCutOutputData_wellFormed source deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) true) d epsilon :=
          lintegral_sameSideStep_joint_readback deletion full d epsilon shape sameSide F hF
        _ = _ := tailLaw d hd epsilon he _ (measurable_step_observation K hW)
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
        fun input => W (selectedFlux next d epsilon input.1, input.2)
      have hF : Measurable F := hW.comp
        (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk measurable_snd)
      calc
        _ = ∫⁻ state, ∫⁻ output, W (selectedFlux next d epsilon state, output)
            ∂K state ∂actualSource A
              (generalCutOutputData_wellFormed source deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) true) d epsilon :=
          lintegral_mixedStep_joint_readback deletion full d epsilon shape upper lower
            upperSide lowerSide upperFixed lowerFixed F hF
        _ = _ := tailLaw d hd epsilon he _ (measurable_step_observation K hW)

/-- Finite actual joint transport of the complete current state and its
literal selected incoming-flux product. Choices and orientations are made
jointly with the source law, before dimension, epsilon, and the full test.
No internal matching hypothesis is supplied. -/
theorem exists_lintegral_original_eq_flux_observation
    (mask : Mask spine) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (choices : Choices mask) (orientations : Orientations mask),
      IncomingWitness mask choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable W →
      (∫⁻ state, W (selectedFlux mask d epsilon state, state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
          angularFluxTracePairing mask choices full d epsilon W := by
  obtain ⟨choices, orientations, incoming, law⟩ := exists_canonical_observation mask full
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he W hW
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    (canonicalSchedule wf) wf.linePathWellFormed presentations (canonicalFamily wf) epsilon]
  exact law d hd epsilon he W hW

/-- The SAME observation theorem also applies to the independently defined
native spine source. This is an integrated identity, not a pointwise native
kernel/angular fiber identification. -/
theorem exists_lintegral_nativeMeasure_eq_flux_observation
    (mask : Mask spine) (full : data.IsFull) :
    ∃ (choices : Choices mask) (orientations : Orientations mask),
      IncomingWitness mask choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable W →
      (∫⁻ state, W (selectedFlux mask d epsilon state, state)
        ∂nativeMeasure spine full d epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
          angularFluxTracePairing mask choices full d epsilon W := by
  obtain ⟨choices, orientations, incoming, law⟩ :=
    exists_lintegral_original_eq_flux_observation mask full
      (canonicalSchedule wf) (canonicalFamily wf)
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he W hW
  rw [nativeMeasure_eq_scheduledRegularJointMeasure spine full
    (canonicalSchedule wf) (canonicalFamily wf) d epsilon]
  exact law d hd epsilon he W hW

/-- A mismatched accumulated product has zero weighted pairing, for any
whole-state measurable test. The original selected surface scalar remains
visible: this theorem neither cancels it nor asserts fixed-theta support. -/
theorem exists_weighted_flux_mismatch_zero (mask : Mask spine) (full : data.IsFull) :
    ∃ (choices : Choices mask) (orientations : Orientations mask),
      IncomingWitness mask choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
        angularFluxTracePairing mask choices full d epsilon
          (fun obs => if obs.1 = selectedFlux mask d epsilon obs.2 then 0 else Q obs.2) = 0 := by
  obtain ⟨choices, orientations, incoming, law⟩ := exists_canonical_observation mask full
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he Q hQ
  let W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    fun obs => if obs.1 = selectedFlux mask d epsilon obs.2 then 0 else Q obs.2
  have hW : Measurable W := Measurable.ite
    (measurableSet_eq_fun measurable_fst
      ((measurable_selectedFlux mask d epsilon).comp measurable_snd))
    measurable_const (hQ.comp measurable_snd)
  calc
    _ = ∫⁻ state, W (selectedFlux mask d epsilon state, state)
        ∂actualSource data wf d epsilon := (law d hd epsilon he W hW).symm
    _ = 0 := by simp only [W, ite_true, lintegral_zero]

end

end Boltzmann.Molecule.ActualSelectedSpineFluxObservation
