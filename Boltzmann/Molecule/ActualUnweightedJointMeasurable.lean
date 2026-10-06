module

public import Boltzmann.Molecule.ActualMixedUnweightedTrace
public import Boltzmann.Molecule.ActualTerminalNamedAngularSource

/-!
# Joint measurable unweighted retained word

This proves bare-observable measurability directly through the SAME seven
Selection constructors. It never cancels the accumulated selected scalar
from a weighted result. The actual terminal-named parameter consumer
supplies the measurable complete integrand needed for the angular product
Tonelli step toward (9.74); native kernels and epsilon factors keep their
current order. No support graph, Y estimate or arbitrary-tree coverage is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualUnweightedJointMeasurable

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualMixedSelectedSpine ActualMixedUnweightedTrace ActualMixedSelectedSource
open ActualNormalThreeAngularChart ActualTerminalNamedAngularSource
open ActualMixedSelectedTerminalMap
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
  have hFlux := hf.comp inputMeas
  have hRead := hr.comp inputMeas
  exact hH.comp (measurable_fst.fst.prodMk
    ((hFlux.mul measurable_snd.fst).prodMk hRead))


/-- Joint measurability of the SAME unweighted current-state word. -/
theorem measurable_normalizedUnweightedTracePairing_parameter
    (selection : Selection tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices selection)
      {Theta : Type*} [MeasurableSpace Theta]
      {H : Theta × (ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞},
      Measurable H →
      Measurable (fun input : Theta × Angles selection d =>
        normalizedUnweightedTracePairing selection choices full d epsilon input.2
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


/-- The actual named-angular complete integrand is measurable, including
bare observables with no selected scalar inserted. This supplies the SAME
retained-word Tonelli consumer without a new measurability premise on R. -/
theorem measurable_named_unweighted_trace
    (selection : Selection tree) (choices : Choices selection)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    {H : (↥(selectedTerminalComponents selection) → AngularVariables d) ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞}
    (hH : Measurable H) :
    Measurable (fun named : ↥(selectedTerminalComponents selection) → AngularVariables d =>
      normalizedUnweightedTracePairing selection choices full d epsilon
        ((terminalCoordinates selection d).symm named) (fun obs => H (named, obs))) := by
  exact (measurable_normalizedUnweightedTracePairing_parameter
    selection d epsilon full choices hH).comp
      (measurable_id.prodMk (terminalCoordinates selection d).symm.measurable)

end

end Boltzmann.Molecule.ActualUnweightedJointMeasurable

