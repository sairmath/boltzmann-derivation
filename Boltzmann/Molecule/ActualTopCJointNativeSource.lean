module

public import Boltzmann.Molecule.ActualNormalCJointReadback
public import Boltzmann.Molecule.ActualTopCNativeSource

/-!
# Genuine joint free/original source through the copied top-C kernel

The complete free raw coordinate is retained in the
test when passing from C2326's genuine two-variable source to the independently
defined native retained-top law. Its replacement is justified only under
the SAME flux-weighted source. The actual copied boundary, complete parent
state, all spectators, signed clocks and true C scattering remain unchanged.
This is the joint producer consumed by actual fixed-child refinement, not
an assumed correspondence or a claim for arbitrary nonfull parents.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCJointNativeSource

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputNormalization
open GeneralCutRawStateRecovery RetainedFixedTopDisintegration
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCNativeState
open ActualNormalCFreeReadback ActualNormalCFixedReadback
open ActualNormalThreeAngularChart ActualTopCCopiedAnchor ActualTopCNativeGeometry
open ActualTopCFixedState ActualTopCNativeAngular ActualTopCWeightedSupport
open ActualTopCWeightedReadback
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S false)

private theorem normalization
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon) *
      ENNReal.ofReal (epsilon ^ (d - 1)) = 1 := by
  let A : ℝ≥0∞ := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon)
  let E : ℝ≥0∞ := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon)
  let C : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
  have positive : 0 < definition73AssociatedEpsilonFactor d (Free) epsilon := by
    unfold definition73AssociatedEpsilonFactor
    positivity
  have product : A * E =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) := by
    dsimp only [A, E]
    rw [← ENNReal.ofReal_mul positive.le,
      generalCutOutput_associatedEpsilonFactor_mul source wf S d he.ne']
  have padded : A * (E * C) = A * 1 := by
    rw [← mul_assoc, product,
      ActualNormalThreeNormalization.ofReal_generalCut_mul_surfaceScalar source wf S shape d he,
      mul_one]
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr positive).ne'
    ENNReal.ofReal_ne_top).mp padded

/-- Complete joint source law at the SAME actual copied top tuple. The
test can depend on all free variables and all original variables together. -/
theorem lintegral_original_joint_eq_free_retained
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ original, Q (actualFreeReader source wf site original, original)
      ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
    ∫⁻ state, ∫⁻ next,
      Q (state, recoverOriginalCutPair source wf S d (state, next))
      ∂retainedFixedTopKernel (nativeSchedule source wf site) fixedPath
        (nativePresentations source wf site full kind shape presentations) epsilon
        (copiedTop source wf site full state)
      ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
        (freePresentations source wf site
          (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  let P := chosenPresentations source wf site full kind shape presentations
  let pB := nativePresentations source wf site full kind shape presentations
  let scheduleB := nativeSchedule source wf site
  let atom := nativeAtom source wf site shape
  let mu := (freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
    (d := d) (freePresentations source wf site P) epsilon
  letI : SFinite mu :=
    (freeSchedule source wf site schedule).sFinite_definition73ScheduledRegularJointMeasure
      (freePresentations source wf site P) epsilon
  let C : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
  let E : ℝ≥0∞ := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon)
  let R := restoration source wf site full kind shape (d := d)
    schedule first presentations epsilon
  let N := nativeState source wf site full kind shape (d := d)
    schedule first presentations epsilon
  let T := fun pair : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free) =>
    Q (pair.2, recoverOriginalCutPair source wf S d (pair.2, N pair))
  let F := fun pair : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free) =>
    angularFlux source wf site full kind shape pair * T pair
  let G := fun state : Definition73AllEdgeRealAssociatedVariables d (Free) =>
    ∫⁻ next, Q (state, recoverOriginalCutPair source wf S d (state, next))
      ∂retainedFixedTopKernel scheduleB fixedPath pB epsilon (copiedTop source wf site full state)
  have hN : Measurable N :=
    measurable_nativeState source wf site full kind shape schedule first presentations epsilon
  have hR : Measurable R :=
    measurable_restoration source wf site full kind shape schedule first presentations epsilon
  have hT : Measurable T := hQ.comp
    (measurable_snd.prodMk ((measurable_recoverOriginalCutPair source wf S d).comp
      (measurable_snd.prodMk hN)))
  have hflux := measurable_angularFlux source wf site full kind shape (d := d)
  have hF : Measurable F := hflux.mul hT
  have recovered : (fun pair => Q (pair.2, R pair)) =ᵐ[
      weightedSource source wf site full kind shape (d := d) schedule presentations epsilon] T := by
    filter_upwards [ae_weightedSource_actualFreeReader source wf site full kind shape
      schedule first presentations hd he,
      ae_weightedSource_fixedState_native source wf site full kind shape
        schedule first presentations hd he] with pair freeRead nativeRead
    have read := recoverOriginalCutPair_read source wf S d (R pair)
    change recoverOriginalCutPair source wf S d
      (actualFreeReader source wf site (R pair), actualFixedReader source wf site (R pair)) =
        R pair at read
    rw [freeRead, nativeRead] at read
    exact congrArg (fun original => Q (pair.2, original)) read.symm
  have hJoint : Measurable (fun pair : AngularVariables d ×
      Definition73AllEdgeRealAssociatedVariables d (Free) => Q (pair.2, R pair)) :=
    hQ.comp (measurable_snd.prodMk hR)
  have jointAngular :
      C * (∫⁻ theta : AngularVariables d, ∫⁻ state,
        angularFlux source wf site full kind shape (theta, state) * Q (state, R (theta, state))
        ∂mu ∂angularMeasure d) = C * (∫⁻ theta : AngularVariables d, ∫⁻ state,
        F (theta, state) ∂mu ∂angularMeasure d) := by
    have hDensity : Measurable (fun pair : AngularVariables d ×
        Definition73AllEdgeRealAssociatedVariables d (Free) =>
        C * angularFlux source wf site full kind shape pair) := measurable_const.mul hflux
    have fromDensity := lintegral_withDensity_eq_lintegral_mul
      ((angularMeasure d).prod mu) hDensity hJoint
    have toDensity := lintegral_withDensity_eq_lintegral_mul
      ((angularMeasure d).prod mu) hDensity hT
    have equality := lintegral_congr_ae recovered
    change (∫⁻ pair, Q (pair.2, R pair) ∂((angularMeasure d).prod mu).withDensity
      (fun pair => C * angularFlux source wf site full kind shape pair)) =
      ∫⁻ pair, T pair ∂((angularMeasure d).prod mu).withDensity
        (fun pair => C * angularFlux source wf site full kind shape pair) at equality
    rw [fromDensity, toDensity] at equality
    simp only [Pi.mul_apply, mul_assoc] at equality
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at equality
    exact (congrArg (fun value : ℝ≥0∞ => C * value)
      (lintegral_prod _ (hflux.mul hJoint).aemeasurable)).symm.trans
      (equality.trans (congrArg (fun value : ℝ≥0∞ => C * value)
        (lintegral_prod _ hF.aemeasurable)))
  have localLaw : (fun state => ∫⁻ theta, F (theta, state) ∂angularMeasure d) =ᵐ[mu]
      (fun state => E * G state) := by
    filter_upwards [ae_freeSource_copied_first_anchor source wf site full kind shape
      schedule first presentations epsilon] with state anchors
    let firstTop := firstFixedTop source wf site full kind shape schedule first presentations atom
    have hQstate : Measurable (fun next : Definition73AllEdgeRealAssociatedVariables d (Fixed) =>
        Q (state, recoverOriginalCutPair source wf S d (state, next))) :=
      hQ.comp (measurable_const.prodMk ((measurable_recoverOriginalCutPair source wf S d).comp
        (measurable_const.prodMk measurable_id)))
    have law := ActualTopCAngularVariables.lintegral_retainedFixedTopKernel_C_original_angular
      hd scheduleB fixedPath pB (fixed_one source wf site shape)
      (topShape source wf site full kind shape presentations atom)
      (fixedShape source wf site full kind shape schedule first presentations atom)
      (fixed_kind source wf site kind atom) he (copiedTop source wf site full state) hQstate
    change E * G state = ∫⁻ theta : AngularVariables d,
      ActualTopCAngularVariables.flux (copiedTop source wf site full state firstTop) theta *
        Q (state, recoverOriginalCutPair source wf S d (state, N (theta, state)))
        ∂angularMeasure d at law
    apply Eq.symm
    refine law.trans (lintegral_congr fun theta => ?_)
    have fluxRead : ActualTopCAngularVariables.flux
        (copiedTop source wf site full state firstTop) theta =
        angularFlux source wf site full kind shape (theta, state) := by
      rw [anchors atom]
      rfl
    exact congrArg (fun coefficient : ℝ≥0∞ => coefficient * T (theta, state)) fluxRead
  calc
    _ = C * ∫⁻ theta : AngularVariables d, ∫⁻ state,
        angularFlux source wf site full kind shape (theta, state) * Q (state, R (theta, state))
          ∂mu ∂angularMeasure d :=
      ActualNormalCJointReadback.lintegral_original_eq_top_angular_joint source wf site full kind shape
        schedule first presentations originalSchedule originalPresentations hd he hQ
    _ = C * ∫⁻ theta : AngularVariables d, ∫⁻ state, F (theta, state)
        ∂mu ∂angularMeasure d := jointAngular
    _ = C * ∫⁻ state, ∫⁻ theta : AngularVariables d, F (theta, state)
        ∂angularMeasure d ∂mu :=
      congrArg (fun value : ℝ≥0∞ => C * value) (lintegral_lintegral_swap hF.aemeasurable)
    _ = C * ∫⁻ state, E * G state ∂mu :=
      congrArg (fun value : ℝ≥0∞ => C * value) (lintegral_congr_ae localLaw)
    _ = C * (E * ∫⁻ state, G state ∂mu) :=
      congrArg (fun value : ℝ≥0∞ => C * value)
        (lintegral_const_mul' E G ENNReal.ofReal_ne_top)
    _ = _ := by
      rw [← mul_assoc, mul_comm C E, normalization source wf site shape d he, one_mul]

end
end Boltzmann.Molecule.ActualTopCJointNativeSource
