module

public import Boltzmann.Molecule.ActualNormalCFreeRawAngular
public import Boltzmann.Molecule.ActualNormalThreeAngularChart
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# A genuine normal-C angular variable outside the actual free raw source

The existing bottom-last C source law is regrouped on the SAME signed-time,
unnormalized sphere and partner-velocity product used for normal-O extraction.
Nonnegative Tonelli puts that angular variable outside the actual free source.
The original and free schedules and presentation families may be the caller's
own choices: their equality is supplied by the proved construction-independence
theorem, not by an alignment premise. Restoration still uses the SAME chosen
last-C chart and its complete original continuation, with one incoming flux.

This is the bottom-last single-C extraction needed by finite mixed extraction,
not a proof of arbitrary selected-terminal coverage or copied-fixed readback.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCAngularOuter

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeRawAngular
open ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed source wf S true)

/-- The same complete single-flux test on the existing angular product. -/
theorem measurable_productTest
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d (Free) ×
        AngularVariables d =>
      incomingFlux source wf site full kind shape pair.1 pair.2.2.1 pair.2.2.2 *
        Q (ActualNormalCFreeRawAngular.restore source wf site full kind shape
          schedule last presentations epsilon pair.1 pair.2.1 pair.2.2.1 pair.2.2.2)) := by
  let A := Definition73AllEdgeRealAssociatedVariables d (Free) × AngularVariables d
  exact (measurable_angularTest source wf site full kind shape
    schedule last presentations epsilon hQ).comp
      (f := fun pair : A => (((pair.1, pair.2.1), pair.2.2.1), pair.2.2.2))
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd.fst |>.prodMk
        measurable_snd.snd.snd)

/-- The actual bottom-C source with one outer angular variable and the
caller's actual free source. Both construction-choice changes are proved,
and all anchors remain dependent on the current retained raw state. -/
theorem lintegral_original_eq_angular_free
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (remainingSchedule : (Free).Definition73AtomLinearization)
    (remainingPresentations : (Free).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    let P := chosenPresentations source wf site full kind shape presentations
    (∫⁻ state, Q state
      ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ theta : AngularVariables d, ∫⁻ state,
          incomingFlux source wf site full kind shape state theta.2.1 theta.2.2 *
            Q (ActualNormalCFreeRawAngular.restore source wf site full kind shape
              schedule last P epsilon state theta.1 theta.2.1 theta.2.2)
          ∂remainingSchedule.definition73ScheduledRegularJointMeasure remainingPresentations epsilon
          ∂angularMeasure d := by
  let P := chosenPresentations source wf site full kind shape presentations
  let mu := remainingSchedule.definition73ScheduledRegularJointMeasure
    (d := d) remainingPresentations epsilon
  letI : SFinite mu := remainingSchedule.sFinite_definition73ScheduledRegularJointMeasure
    remainingPresentations epsilon
  let F : Definition73AllEdgeRealAssociatedVariables d (Free) × AngularVariables d → ℝ≥0∞ :=
    fun pair => incomingFlux source wf site full kind shape pair.1 pair.2.2.1 pair.2.2.2 *
      Q (ActualNormalCFreeRawAngular.restore source wf site full kind shape
        schedule last P epsilon pair.1 pair.2.1 pair.2.2.1 pair.2.2.2)
  have hF : Measurable F :=
    measurable_productTest source wf site full kind shape schedule last P epsilon hQ
  have regroup (state : Definition73AllEdgeRealAssociatedVariables d (Free)) :
      (∫⁻ theta, F (state, theta) ∂angularMeasure d) =
        ∫⁻ time : ℝ, ∫⁻ normal : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          F (state, (time, (normal, velocity)))
          ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume := by
    have hstate : Measurable (fun theta : AngularVariables d => F (state, theta)) :=
      hF.comp (f := fun theta : AngularVariables d => (state, theta))
        (measurable_const.prodMk measurable_id)
    unfold angularMeasure
    rw [lintegral_prod _ hstate.aemeasurable]
    apply lintegral_congr
    intro time
    exact lintegral_prod _
      (hstate.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have originalChoice := originalSchedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    schedule wf.linePathWellFormed originalPresentations P epsilon (d := d)
  have freeChoice := (freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure_eq_of_choices
    remainingSchedule freePath
      (freePresentations source wf site P) remainingPresentations epsilon (d := d)
  calc
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ state, ∫⁻ time : ℝ, ∫⁻ normal : HardSphere.CollisionNormal d,
          ∫⁻ velocity : Velocity d, F (state, (time, (normal, velocity)))
            ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume ∂mu := by
      rw [originalChoice]
      have original := lintegral_regularJoint_eq_free_raw_angular source wf site
        full kind shape schedule last presentations hd he hQ
      dsimp only at original
      rw [freeChoice] at original
      exact original
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ state, ∫⁻ theta, F (state, theta) ∂angularMeasure d ∂mu :=
      congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
        (lintegral_congr (fun state => (regroup state).symm))
    _ = _ := congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
      (lintegral_lintegral_swap hF.aemeasurable)

end

end Boltzmann.Molecule.ActualNormalCAngularOuter
