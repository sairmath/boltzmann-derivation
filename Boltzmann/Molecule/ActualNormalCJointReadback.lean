module

public import Boltzmann.Molecule.ActualNormalCNativeFactory
public import Boltzmann.Molecule.ActualNormalCWeightedSupport
public import Boltzmann.Molecule.ActualTopCWeightedReadback

/-!
# Actual normal-C joint free/original angular readback

The existing restoration pushforward and complete weighted free readback
retain an arbitrary measurable observation of BOTH the actual free raw
reader and the complete original raw state. There is exactly one flux and
one radius factor. No assertion is transferred to the unweighted product.

The final producer chooses the actual fixed side and an extreme original
schedule before dimension, radius and the joint observation. The top branch
uses the existing genuine C restoration, including its scattering and sign;
no O-style identity or new compatibility premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCJointReadback

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open GeneralCutOutputAtomKernel
open ActualNormalCSourceReadback ActualNormalCBottomAngular
open ActualNormalCFreeReadback ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)

private theorem measurable_actualFreeReader {d : ℕ} :
    Measurable (actualFreeReader source wf site (d := d)) :=
  (measurable_generalCutOutputState source wf S true).comp
    (measurable_generalCutOriginalState wf.linePathWellFormed
      wf.parentAcyclic S d)

/-- Complete joint observation for the genuine bottom-fixed, last-C
source. The free coordinate is replaced only under its proved weighted AE
readback, retaining every edge, spectator, empty line and signed clock. -/
theorem lintegral_original_eq_bottom_angular_joint
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {F : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ original, F (actualFreeReader source wf site original, original)
      ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ theta : AngularVariables d, ∫⁻ state,
          ActualNormalCWeightedSupport.angularFlux source wf site full kind shape (theta, state) *
            F (state, ActualNormalCWeightedSupport.restoration source wf site full kind shape
              schedule last presentations epsilon (theta, state))
          ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
            (freePresentations source wf site
              (chosenPresentations source wf site full kind shape presentations)) epsilon
          ∂angularMeasure d := by
  let P := chosenPresentations source wf site full kind shape presentations
  let mu := (freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
    (d := d) (freePresentations source wf site P) epsilon
  letI : SFinite mu :=
    (freeSchedule source wf site schedule).sFinite_definition73ScheduledRegularJointMeasure
      (freePresentations source wf site P) epsilon
  let R := ActualNormalCWeightedSupport.restoration source wf site full kind shape
    (d := d) schedule last presentations epsilon
  let flux := ActualNormalCWeightedSupport.angularFlux source wf site full kind shape (d := d)
  have hR : Measurable R :=
    ActualNormalCWeightedSupport.measurable_restoration source wf site full kind shape
      schedule last presentations epsilon
  have hflux : Measurable flux :=
    ActualNormalCWeightedSupport.measurable_angularFlux source wf site full kind shape
  have hOriginal : Measurable (fun original : Definition73AllEdgeRealAssociatedVariables d (M) =>
      F (actualFreeReader source wf site original, original)) :=
    hF.comp ((measurable_actualFreeReader source wf site).prodMk measurable_id)
  have hJoint : Measurable (fun pair : AngularVariables d ×
      Definition73AllEdgeRealAssociatedVariables d (Free) => F (pair.2, R pair)) :=
    hF.comp (measurable_snd.prodMk hR)
  have hmap := ActualNormalCWeightedSupport.weightedSource_map_restoration
    source wf site full kind shape schedule last presentations
      originalSchedule originalPresentations hd he
  calc
    _ = ∫⁻ pair, F (actualFreeReader source wf site (R pair), R pair)
        ∂ActualNormalCWeightedSupport.weightedSource source wf site full kind shape
          schedule presentations epsilon := by
      rw [← hmap, lintegral_map hOriginal hR]
    _ = ∫⁻ pair, F (pair.2, R pair)
        ∂ActualNormalCWeightedSupport.weightedSource source wf site full kind shape
          schedule presentations epsilon := by
      apply lintegral_congr_ae
      filter_upwards [ActualNormalCWeightedSupport.ae_weightedSource_actualFreeReader
        source wf site full kind shape schedule last presentations hd he] with pair readback
      rw [show actualFreeReader source wf site (R pair) = pair.2 from readback]
    _ = ∫⁻ pair, (ENNReal.ofReal (epsilon ^ (d - 1)) * flux pair) * F (pair.2, R pair)
        ∂(angularMeasure d).prod mu :=
      lintegral_withDensity_eq_lintegral_mul _ (measurable_const.mul hflux) hJoint
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ pair, flux pair * F (pair.2, R pair) ∂(angularMeasure d).prod mu := by
      simp only [mul_assoc]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
      (lintegral_prod _ (hflux.mul hJoint).aemeasurable)

/-- Complete joint observation for the genuine top-fixed, first-C
source. Its existing restoration retains the reverse C scatter, positive
radius partner and original signed clock; only weighted AE readback is used. -/
theorem lintegral_original_eq_top_angular_joint
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {F : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ original, F (actualFreeReader source wf site original, original)
      ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ theta : AngularVariables d, ∫⁻ state,
          ActualTopCWeightedSupport.angularFlux source wf site full kind shape (theta, state) *
            F (state, ActualTopCWeightedSupport.restoration source wf site full kind shape
              schedule first presentations epsilon (theta, state))
          ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
            (freePresentations source wf site
              (chosenPresentations source wf site full kind shape presentations)) epsilon
          ∂angularMeasure d := by
  let P := chosenPresentations source wf site full kind shape presentations
  let mu := (freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
    (d := d) (freePresentations source wf site P) epsilon
  letI : SFinite mu :=
    (freeSchedule source wf site schedule).sFinite_definition73ScheduledRegularJointMeasure
      (freePresentations source wf site P) epsilon
  let R := ActualTopCWeightedSupport.restoration source wf site full kind shape
    (d := d) schedule first presentations epsilon
  let flux := ActualTopCWeightedSupport.angularFlux source wf site full kind shape (d := d)
  have hR : Measurable R :=
    ActualTopCWeightedSupport.measurable_restoration source wf site full kind shape
      schedule first presentations epsilon
  have hflux : Measurable flux :=
    ActualTopCWeightedSupport.measurable_angularFlux source wf site full kind shape
  have hOriginal : Measurable (fun original : Definition73AllEdgeRealAssociatedVariables d (M) =>
      F (actualFreeReader source wf site original, original)) :=
    hF.comp ((measurable_actualFreeReader source wf site).prodMk measurable_id)
  have hJoint : Measurable (fun pair : AngularVariables d ×
      Definition73AllEdgeRealAssociatedVariables d (Free) => F (pair.2, R pair)) :=
    hF.comp (measurable_snd.prodMk hR)
  have hmap := ActualTopCWeightedSupport.weightedSource_map_restoration
    source wf site full kind shape schedule first presentations
      originalSchedule originalPresentations hd he
  calc
    _ = ∫⁻ pair, F (actualFreeReader source wf site (R pair), R pair)
        ∂ActualTopCWeightedSupport.weightedSource source wf site full kind shape
          schedule presentations epsilon := by
      rw [← hmap, lintegral_map hOriginal hR]
    _ = ∫⁻ pair, F (pair.2, R pair)
        ∂ActualTopCWeightedSupport.weightedSource source wf site full kind shape
          schedule presentations epsilon := by
      apply lintegral_congr_ae
      filter_upwards [ActualTopCWeightedReadback.ae_weightedSource_actualFreeReader
        source wf site full kind shape schedule first presentations hd he] with pair readback
      rw [show actualFreeReader source wf site (R pair) = pair.2 from readback]
    _ = ∫⁻ pair, (ENNReal.ofReal (epsilon ^ (d - 1)) * flux pair) * F (pair.2, R pair)
        ∂(angularMeasure d).prod mu :=
      lintegral_withDensity_eq_lintegral_mul _ (measurable_const.mul hflux) hJoint
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ pair, flux pair * F (pair.2, R pair) ∂(angularMeasure d).prod mu := by
      simp only [mul_assoc]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
      (lintegral_prod _ (hflux.mul hJoint).aemeasurable)

/-- The actual fixed port, legal extreme schedule and same transported
chosen-family slots are chosen geometrically, before every analytic input.
Each branch supplies the full joint observation required at a selected C
step of a finite free-spine induction, with current-parent fullness explicit. -/
theorem exists_extreme_angular_joint
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    ∃ (port : (Fixed).Port) (schedule : (M).Definition73AtomLinearization),
      (Fixed).edgeForm ((Fixed).portEdge port) = .nonemptyEnd .fixed ∧
      (∀ other : (Fixed).Port,
        (Fixed).edgeForm ((Fixed).portEdge other) = .nonemptyEnd .fixed ↔ other = port) ∧
      (((Fixed).portSide port = .top ∧
        ∃ first : (schedule.indexOf site).val = 0,
        (∀ atom : (Fixed).Atom,
          (ActualNormalCNativeState.nativePresentations source wf site full kind shape
            presentations atom).topPortAtSlot 0 = port) ∧
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∀ (originalSchedule : (M).Definition73AtomLinearization)
            (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
            (F : Definition73AllEdgeRealAssociatedVariables d (Free) ×
              Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞),
          Measurable F →
          (∫⁻ original, F (actualFreeReader source wf site original, original)
            ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
            ENNReal.ofReal (epsilon ^ (d - 1)) *
              ∫⁻ theta : AngularVariables d, ∫⁻ state,
                ActualTopCWeightedSupport.angularFlux source wf site full kind shape (theta, state) *
                  F (state, ActualTopCWeightedSupport.restoration source wf site full kind shape
                    schedule first presentations epsilon (theta, state))
                ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
                  (freePresentations source wf site
                    (chosenPresentations source wf site full kind shape presentations)) epsilon
                ∂angularMeasure d) ∨
       ((Fixed).portSide port = .bottom ∧
        ∃ last : (schedule.indexOf site).val + 1 = (M).atomCount,
        (∀ atom : (Fixed).Atom,
          (ActualNormalCNativeState.nativePresentations source wf site full kind shape
            presentations atom).bottomPortAtSlot 0 = port) ∧
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∀ (originalSchedule : (M).Definition73AtomLinearization)
            (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
            (F : Definition73AllEdgeRealAssociatedVariables d (Free) ×
              Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞),
          Measurable F →
          (∫⁻ original, F (actualFreeReader source wf site original, original)
            ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
            ENNReal.ofReal (epsilon ^ (d - 1)) *
              ∫⁻ theta : AngularVariables d, ∫⁻ state,
                ActualNormalCWeightedSupport.angularFlux source wf site full kind shape (theta, state) *
                  F (state, ActualNormalCWeightedSupport.restoration source wf site full kind shape
                    schedule last presentations epsilon (theta, state))
                ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
                  (freePresentations source wf site
                    (chosenPresentations source wf site full kind shape presentations)) epsilon
                ∂angularMeasure d)) := by
  obtain ⟨port, schedule, fixedForm, uniqueFixed, alternatives⟩ :=
    ActualNormalCNativeFactory.exists_extreme_native_source
      source wf site full kind shape presentations
  refine ⟨port, schedule, fixedForm, uniqueFixed, ?_⟩
  rcases alternatives with ⟨side, first, slots, _native⟩ | ⟨side, last, slots, _native⟩
  · refine Or.inl ⟨side, first, slots, ?_⟩
    intro d hd epsilon he originalSchedule originalPresentations F hF
    exact lintegral_original_eq_top_angular_joint source wf site full kind shape
      schedule first presentations originalSchedule originalPresentations hd he hF
  · refine Or.inr ⟨side, last, slots, ?_⟩
    intro d hd epsilon he originalSchedule originalPresentations F hF
    exact lintegral_original_eq_bottom_angular_joint source wf site full kind shape
      schedule last presentations originalSchedule originalPresentations hd he hF

end

end Boltzmann.Molecule.ActualNormalCJointReadback
