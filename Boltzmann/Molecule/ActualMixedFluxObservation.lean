module

public import Boltzmann.Molecule.ActualMixedSelectedFluxWeight
public import Boltzmann.Molecule.ActualKeptCFreeReadback
public import Boltzmann.Molecule.ActualCFluxJointSource
public import Boltzmann.Molecule.ActualSelectedAngularFreeReadback
public import Boltzmann.Molecule.ActualSelectedFreeSpineAngular
public import Boltzmann.Molecule.ActualMixedSelectedSource

/-!
# Actual normalized mixed C/O flux observation

The complete current state and the literal selected incoming-flux product
are transported together. Every selected flux remains BOTH the angular
weight and a factor in the observation. Kept C/O kernels and their fixed
child epsilon factors retain their original positions; the leaf keeps its
own epsilon factor. This is not a deweighted remainder or a fixed-angle
support theorem. All geometric choices precede the analytic parameters.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedFluxObservation

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputNormalization
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedFluxWeight
open ActualNativeKeptFreeReadback ActualSelectedAngularFreeReadback
open ActualNormalThreeAngularChart
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

private instance sFinite_actualSource (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) : SFinite (actualSource data wf d epsilon) :=
  (canonicalSchedule wf).sFinite_definition73ScheduledRegularJointMeasure
    (canonicalFamily wf) epsilon

/-- The actual normalized dependent word, observing its selected product
without removing any selected density or changing a kept kernel. -/
def normalizedFluxTracePairing {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree)
    (choices : Choices selection) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (theta : Angles selection d)
    (W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    ℝ≥0∞ :=
  match selection with
  | .leaf data wf =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ state, W (1, state) ∂actualSource data wf d epsilon
  | .normalKeep deletion shape _free next =>
      normalizedFluxTracePairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, W (obs.1, output) ∂normalStepKernel deletion full shape d epsilon obs.2)
  | .normalSelect deletion _shape _free next =>
      normalizedFluxTracePairing next choices.2
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta.2
        (fun obs => flux deletion choices.1 obs.2 theta.1 *
          W (flux deletion choices.1 obs.2 theta.1 * obs.1,
            restore deletion choices.1 epsilon obs.2 theta.1))
  | .sameSideTwo deletion shape sameSide _free next =>
      normalizedFluxTracePairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, W (obs.1, output)
            ∂sameSideStepKernel deletion full shape sameSide d epsilon obs.2)
  | .mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed _free next =>
      normalizedFluxTracePairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, W (obs.1, output) ∂mixedStepKernel deletion full shape upper lower
            upperSide lowerSide upperFixed lowerFixed d epsilon obs.2)
  | .collisionKeep path site kind shape _free next =>
      normalizedFluxTracePairing next choices.2
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) d epsilon theta
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ path (Finset.univ.erase site) false).incidence epsilon) *
          ∫⁻ output, W (obs.1, output)
            ∂ActualNormalCRecoveredStep.stepKernel _ path site full kind shape choices.1
              d epsilon obs.2)
  | .collisionSelect path site kind shape _free next =>
      normalizedFluxTracePairing next choices.2
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) d epsilon theta.2
        (fun obs => ActualNormalCStepAngular.flux _ path site full kind shape choices.1
            obs.2 theta.1 *
          W (ActualNormalCStepAngular.flux _ path site full kind shape choices.1
              obs.2 theta.1 * obs.1,
            ActualNormalCStepAngular.restore _ path site full kind shape choices.1
              epsilon obs.2 theta.1))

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

private theorem measurable_step_observation
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : ℝ≥0∞) (K : Kernel X Y) [IsSFiniteKernel K]
    {W : ℝ≥0∞ × Y → ℝ≥0∞} (hW : Measurable W) :
    Measurable (fun obs : ℝ≥0∞ × X => c * ∫⁻ output, W (obs.1, output) ∂K obs.2) := by
  have lifted := measurable_step_observation_parameter c K
    (Theta := Unit) (hW.comp measurable_snd)
  exact lifted.comp (f := fun obs : ℝ≥0∞ × X => ((), obs))
    (measurable_const.prodMk measurable_id)

private theorem measurable_selected_observation_parameter
    {X Y A Theta : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace Theta]
    {f : X × A → ℝ≥0∞} {r : X × A → Y}
    (hf : Measurable f) (hr : Measurable r)
    {H : Theta × (ℝ≥0∞ × Y) → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun point : (Theta × A) × (ℝ≥0∞ × X) =>
      f (point.2.2, point.1.2) *
        H (point.1.1, (f (point.2.2, point.1.2) * point.2.1,
          r (point.2.2, point.1.2)))) := by
  have inputMeas : Measurable (fun point : (Theta × A) × (ℝ≥0∞ × X) =>
      (point.2.2, point.1.2)) := measurable_snd.snd.prodMk measurable_fst.snd
  have hFlux := hf.comp inputMeas
  have hRead := hr.comp inputMeas
  exact hFlux.mul (hH.comp (measurable_fst.fst.prodMk
    ((hFlux.mul measurable_snd.fst).prodMk hRead)))

/-- Joint external-parameter and angular measurability of the actual
normalized observation, with its full dependent kept-kernel word. -/
theorem measurable_normalizedFluxTracePairing_parameter
    (selection : Selection tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices selection)
      {Theta : Type*} [MeasurableSpace Theta]
      {H : Theta × (ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞},
      Measurable H →
      Measurable (fun input : Theta × Angles selection d =>
        normalizedFluxTracePairing selection choices full d epsilon input.2
          (fun obs => H (input.1, obs))) := by
  induction selection with
  | @leaf data wf =>
      intro full choices Theta _ H hH
      have body : Measurable (fun point : Theta ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence =>
          H (point.1, (1, point.2))) :=
        hH.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      exact measurable_const.mul
        ((body.lintegral_prod_right' (ν := actualSource data wf d epsilon)).comp measurable_fst)
  | normalKeep deletion shape free next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices
        (measurable_step_observation_parameter _ (normalStepKernel deletion full shape d epsilon) hH)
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
  | sameSideTwo deletion shape sameSide free next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices
        (measurable_step_observation_parameter _
          (sameSideStepKernel deletion full shape sameSide d epsilon) hH)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices
        (measurable_step_observation_parameter _
          (mixedStepKernel deletion full shape upper lower upperSide lowerSide
            upperFixed lowerFixed d epsilon) hH)
  | collisionKeep path site kind shape free next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) choices.2
        (measurable_step_observation_parameter _
          (ActualNormalCRecoveredStep.stepKernel _ path site full kind shape choices.1 d epsilon) hH)
  | collisionSelect path site kind shape free next ih =>
      intro full choices Theta _ H hH
      have hBody := measurable_selected_observation_parameter
        (ActualNormalCStepAngular.measurable_flux _ path site full kind shape choices.1)
        (ActualNormalCStepAngular.measurable_restore _ path site full kind shape choices.1 epsilon) hH
      have tailMeas := ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        choices.2 hBody
      exact tailMeas.comp
        (f := fun input : Theta × (AngularVariables d × Angles next d) =>
          ((input.1, input.2.1), input.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

/-- Forgetting the scalar gives exactly the existing normalizedPairing at
every angular tuple, without a source, support or measurability premise. -/
theorem normalizedFluxTracePairing_wholeQ (selection : Selection tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices selection) (theta : Angles selection d)
      (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      normalizedFluxTracePairing selection choices full d epsilon theta (fun obs => Q obs.2) =
        normalizedPairing selection choices full d epsilon theta Q := by
  induction selection with
  | leaf data wf => intros; rfl
  | normalKeep deletion shape free next ih =>
      intro full choices theta Q
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta
        (fun state => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, Q output ∂normalStepKernel deletion full shape d epsilon state)
  | normalSelect deletion shape free next ih =>
      intro full choices theta Q
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2
        (fun state => flux deletion choices.1 state theta.1 *
          Q (restore deletion choices.1 epsilon state theta.1))
  | sameSideTwo deletion shape sameSide free next ih =>
      intro full choices theta Q
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta
        (fun state => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, Q output ∂sameSideStepKernel deletion full shape sameSide d epsilon state)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro full choices theta Q
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta
        (fun state => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, Q output ∂mixedStepKernel deletion full shape upper lower
            upperSide lowerSide upperFixed lowerFixed d epsilon state)
  | collisionKeep path site kind shape free next ih =>
      intro full choices theta Q
      exact ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        choices.2 theta
        (fun state => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ path (Finset.univ.erase site) false).incidence epsilon) *
          ∫⁻ output, Q output ∂ActualNormalCRecoveredStep.stepKernel _ path site full kind
            shape choices.1 d epsilon state)
  | collisionSelect path site kind shape free next ih =>
      intro full choices theta Q
      exact ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        choices.2 theta.2
        (fun state => ActualNormalCStepAngular.flux _ path site full kind shape choices.1
            state theta.1 * Q (ActualNormalCStepAngular.restore _ path site full kind
              shape choices.1 epsilon state theta.1))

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
    (selection : Selection tree) (choices : Choices selection) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ)
    (tailLaw : ∀ W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable W →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, W (selectedFlux selection d epsilon state, state)
          ∂actualSource data wf d epsilon) =
          ∫⁻ theta, normalizedFluxTracePairing selection choices full d epsilon theta W
            ∂selectedAngleMeasure selection d)
    (G : (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence) ×
      AngularVariables d → ℝ≥0∞) (hG : Measurable G) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ theta, ∫⁻ state, G ((selectedFlux selection d epsilon state, state), theta)
        ∂actualSource data wf d epsilon ∂angularMeasure d) =
      ∫⁻ pair, normalizedFluxTracePairing selection choices full d epsilon pair.2
        (fun obs => G (obs, pair.1))
        ∂(angularMeasure d).prod (selectedAngleMeasure selection d) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ theta, ∫⁻ rest, normalizedFluxTracePairing selection choices full d epsilon rest
          (fun obs => G (obs, theta)) ∂selectedAngleMeasure selection d
          ∂angularMeasure d := by
      apply lintegral_congr
      intro theta
      exact tailLaw (fun obs => G (obs, theta))
        (hG.comp (f := fun obs => (obs, theta)) (measurable_id.prodMk measurable_const))
    _ = _ := (lintegral_prod _
      (measurable_normalizedFluxTracePairing_parameter selection d epsilon full choices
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

private theorem exists_canonical_observation (selection : Selection tree) :
    ∀ (full : data.IsFull), ∃ (choices : Choices selection) (orientations : Orientations selection),
      IncomingWitness selection choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable W →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, W (selectedFlux selection d epsilon state, state)
          ∂actualSource data wf d epsilon) =
          ∫⁻ theta, normalizedFluxTracePairing selection choices full d epsilon theta W
            ∂selectedAngleMeasure selection d := by
  induction selection with
  | leaf data wf =>
      intro full
      refine ⟨PUnit.unit, PUnit.unit, True.intro, ?_⟩
      intro d _ epsilon _ W _
      simp only [selectedFlux, selectedAngleMeasure, normalizedFluxTracePairing, lintegral_dirac]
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
        fun input => W (selectedFlux next d epsilon input.1, input.2)
      have hF : Measurable F := hW.comp
        (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk measurable_snd)
      have step := lintegral_normalStep_joint_readback deletion full d epsilon shape F hF
      change (∫⁻ state, W (selectedFlux (.normalKeep deletion shape free next) d epsilon state,
        state) ∂actualSource source deletion.sourceWellFormed d epsilon) = _ at step
      rw [step, kept_factor source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d he]
      exact tailLaw d hd epsilon he _ (measurable_step_observation _ K hW)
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
      refine ⟨(old, choices), (swapped, orientations), ⟨headIncoming, incoming⟩, ?_⟩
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
        exact ActualSelectedFreeSpineAngular.incomingWitness_normalSelect_flux
          deletion shape (.leaf A freeWF) (.leaf A freeWF) (.leaf A freeWF)
          (old, PUnit.unit) (swapped, PUnit.unit) ⟨headIncoming, True.intro⟩
          d he state theta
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
      have step := oneStep d hd epsilon he F hF
      change (∫⁻ state,
        W (selectedFlux (.normalSelect deletion shape free next) d epsilon state, state)
          ∂actualSource source deletion.sourceWellFormed d epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ state, ∫⁻ theta, flux deletion old state theta *
            F (state, restore deletion old epsilon state theta)
              ∂angularMeasure d ∂mu at step
      have stepObserved : (∫⁻ state,
          W (selectedFlux (.normalSelect deletion shape free next) d epsilon state, state)
            ∂actualSource source deletion.sourceWellFormed d epsilon) =
          ENNReal.ofReal (epsilon ^ (d - 1)) * ∫⁻ state, ∫⁻ theta,
            G ((selectedFlux next d epsilon state, state), theta)
              ∂angularMeasure d ∂mu := by
        rw [step]
        apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
        apply lintegral_congr
        intro state
        apply lintegral_congr
        intro theta
        dsimp only [F, G]
        rw [headRead state theta]
      rw [stepObserved, ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_original_mul_surfaceScalar deletion shape d he,
        lintegral_lintegral_swap hObserved.aemeasurable]
      exact prepend_selected next choices freeFull d epsilon (tailLaw d hd epsilon he) G hG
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
        fun input => W (selectedFlux next d epsilon input.1, input.2)
      have hF : Measurable F := hW.comp
        (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk measurable_snd)
      have step := lintegral_sameSideStep_joint_readback deletion full d epsilon shape sameSide F hF
      change (∫⁻ state, W (selectedFlux (.sameSideTwo deletion shape sameSide free next)
        d epsilon state, state) ∂actualSource source deletion.sourceWellFormed d epsilon) = _ at step
      rw [step, kept_factor source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d he]
      exact tailLaw d hd epsilon he _ (measurable_step_observation _ K hW)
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
        fun input => W (selectedFlux next d epsilon input.1, input.2)
      have hF : Measurable F := hW.comp
        (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk measurable_snd)
      have step := lintegral_mixedStep_joint_readback deletion full d epsilon shape upper lower
        upperSide lowerSide upperFixed lowerFixed F hF
      change (∫⁻ state, W (selectedFlux (.mixedTwo deletion shape upper lower upperSide
        lowerSide upperFixed lowerFixed free next) d epsilon state, state)
          ∂actualSource source deletion.sourceWellFormed d epsilon) = _ at step
      rw [step, kept_factor source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d he]
      exact tailLaw d hd epsilon he _ (measurable_step_observation _ K hW)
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
        fun input => W (selectedFlux next d epsilon input.1, input.2)
      have hF : Measurable F := hW.comp
        (((measurable_selectedFlux next d epsilon).comp measurable_fst).prodMk measurable_snd)
      have hQ : Measurable (fun state =>
          F (freeReader source path (Finset.univ.erase site) d state, state)) :=
        hF.comp ((measurable_freeReader source path (Finset.univ.erase site) d).prodMk measurable_id)
      have step := ActualNormalCRecoveredStep.lintegral_original_eq_free_step source path site
        full kind shape geometry (canonicalSchedule path) (canonicalFamily path) hd he hQ
      change (∫⁻ state, W (selectedFlux (.collisionKeep path site kind shape free next)
        d epsilon state, state) ∂actualSource source path d epsilon) = _ at step
      have fiber (state : Definition73AllEdgeRealAssociatedVariables d A.incidence) :=
        ActualKeptCFreeReadback.lintegral_stepKernel_joint_readback source path site
          full kind shape geometry d epsilon state F
      rw [step]
      simp_rw [fiber]
      rw [kept_factor source path (Finset.univ.erase site) d he]
      exact tailLaw d hd epsilon he _ (measurable_step_observation _ K hW)
  | @collisionSelect source path site kind shape free next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull source path (Finset.univ.erase site) full
      obtain ⟨geometry⟩ := exists_geometry source path site full kind shape
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨(geometry, choices), orientations, incoming, ?_⟩
      intro d hd epsilon he W hW
      let A := generalCutOutputData source path (Finset.univ.erase site) true
      let F : Definition73AllEdgeRealAssociatedVariables d A.incidence ×
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.incidence) → ℝ≥0∞ :=
        fun input => W (input.2.1 * selectedFlux next d epsilon input.1, input.2.2)
      have hF : Measurable F := hW.comp
        ((measurable_snd.fst.mul
          ((measurable_selectedFlux next d epsilon).comp measurable_fst)).prodMk measurable_snd.snd)
      let G : (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence) ×
          AngularVariables d → ℝ≥0∞ :=
        fun input => ActualNormalCStepAngular.flux source path site full kind shape geometry
            input.1.2 input.2 *
          W (ActualNormalCStepAngular.flux source path site full kind shape geometry
              input.1.2 input.2 * input.1.1,
            ActualNormalCStepAngular.restore source path site full kind shape geometry
              epsilon input.1.2 input.2)
      have inputMeas : Measurable (fun input :
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence) ×
            AngularVariables d => (input.1.2, input.2)) :=
        measurable_fst.snd.prodMk measurable_snd
      have hFlux := (ActualNormalCStepAngular.measurable_flux source path site full kind shape geometry).comp
        (f := fun input :
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence) ×
            AngularVariables d => (input.1.2, input.2)) inputMeas
      have hRestore := (ActualNormalCStepAngular.measurable_restore source path site full kind shape
        geometry epsilon).comp
        (f := fun input :
          (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d A.incidence) ×
            AngularVariables d => (input.1.2, input.2)) inputMeas
      have hG : Measurable G :=
        hFlux.mul (hW.comp ((hFlux.mul measurable_fst.fst).prodMk hRestore))
      have step := ActualCFluxJointSource.lintegral_original_flux_joint_eq_angular_free
        source path site full kind shape geometry (canonicalSchedule path) (canonicalFamily path)
        hd he hF
      change (∫⁻ state, W (selectedFlux (.collisionSelect path site kind shape free next)
          d epsilon state, state) ∂actualSource source path d epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) * ∫⁻ theta, ∫⁻ state,
          G ((selectedFlux next d epsilon state, state), theta)
          ∂actualSource A (generalCutOutputData_wellFormed source path
            (Finset.univ.erase site) true) d epsilon ∂angularMeasure d at step
      rw [step, ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_generalCut_mul_surfaceScalar source path
          (Finset.univ.erase site) shape d he]
      exact prepend_selected next choices freeFull d epsilon (tailLaw d hd epsilon he) G hG

/-- Actual normalized source transport of the SAME selected incoming-flux
product and complete state. Choices, O orientations and their witness are
constructed before dimension, epsilon and the joint test. No native source
law or scalar trace-matching assumption is supplied by the caller. -/
theorem exists_lintegral_original_eq_flux_observation
    (selection : Selection tree) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (choices : Choices selection) (orientations : Orientations selection),
      IncomingWitness selection choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable W →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, W (selectedFlux selection d epsilon state, state)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ theta, normalizedFluxTracePairing selection choices full d epsilon theta W
            ∂selectedAngleMeasure selection d := by
  obtain ⟨choices, orientations, incoming, law⟩ := exists_canonical_observation selection full
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he W hW
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    (canonicalSchedule wf) wf.linePathWellFormed presentations (canonicalFamily wf) epsilon]
  exact law d hd epsilon he W hW

end

end Boltzmann.Molecule.ActualMixedFluxObservation
