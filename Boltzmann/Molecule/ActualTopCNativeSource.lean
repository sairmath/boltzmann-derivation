module

public import Boltzmann.Molecule.ActualTopCNativeAngular
public import Boltzmann.Molecule.ActualNormalThreeNormalization
public import Boltzmann.Molecule.ActualTopCAngularVariables

/-!
# Actual top-C source through the independent retained-top kernel

The same complete original test is recovered from the actual free raw
state and the independently defined retainedFixedTopKernel at its genuine
copiedTop. The native original-coordinate angular formula already uses
the same angularMeasure, PLUS partner shift, signed time and true C output.
Only C2286's OWN-free-source AE event aligns the native copied-anchor flux.
The epsilon cancellation is derived from existing actual cut prefactor
identities by cancelling a positive finite scalar, never an integral.
No mass-one, source/native/anchor premise or finite-mixed closure is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCNativeSource

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputNormalization
open GeneralCutRawStateRecovery RetainedFixedTopDisintegration
open ActualNormalCSourceReadback ActualNormalCBottomAngular
open ActualNormalCNativeState ActualNormalThreeAngularChart
open ActualTopCWeightedSupport ActualTopCCopiedAnchor ActualTopCNativeGeometry
open ActualTopCFixedState ActualTopCNativeAngular
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S false)

/- This is only a corollary of the existing two actual prefactor identities,
not a second atom/edge count or private local angular normalization proof. -/
private theorem fixed_factor_mul_surface
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon) *
      ENNReal.ofReal (epsilon ^ (d - 1)) = 1 := by
  let A : ℝ≥0∞ := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon)
  let E : ℝ≥0∞ := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon)
  let C : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
  have freePositive : 0 < definition73AssociatedEpsilonFactor d (Free) epsilon := by
    unfold definition73AssociatedEpsilonFactor
    positivity
  have product : A * E =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) := by
    dsimp only [A, E]
    rw [← ENNReal.ofReal_mul freePositive.le,
      generalCutOutput_associatedEpsilonFactor_mul source wf S d he.ne']
  have original := ActualNormalThreeNormalization.ofReal_generalCut_mul_surfaceScalar
    source wf S shape d he
  have padded : A * (E * C) = A * 1 := by
    rw [← mul_assoc, product, original, mul_one]
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr freePositive).ne'
    ENNReal.ofReal_ne_top).mp padded

/-- The actual full original raw source is the actual free raw source
followed by its independent native retained-TOP kernel at SAME copied data.
Every original edge, empty free coordinate, signed clock and full Q survives. -/
theorem lintegral_original_eq_free_retained
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ original, Q original
      ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
      ∫⁻ state, ∫⁻ next,
        Q (recoverOriginalCutPair source wf S d (state, next))
        ∂retainedFixedTopKernel (nativeSchedule source wf site) fixedPath
          (nativePresentations source wf site full kind shape presentations) epsilon
          (copiedTop source wf site full state)
        ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
          (freePresentations source wf site
            (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  let P := chosenPresentations source wf site full kind shape presentations
  let pB := nativePresentations source wf site full kind shape presentations
  let scheduleB := nativeSchedule source wf site
  let one := fixed_one source wf site shape
  let atom := nativeAtom source wf site shape
  let mu := (freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
    (d := d) (freePresentations source wf site P) epsilon
  letI : SFinite mu :=
    (freeSchedule source wf site schedule).sFinite_definition73ScheduledRegularJointMeasure
      (freePresentations source wf site P) epsilon
  let C : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
  let E : ℝ≥0∞ := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon)
  let N := ActualTopCFixedState.nativeState source wf site full kind shape (d := d)
    schedule first presentations epsilon
  let F : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free) → ℝ≥0∞ :=
    fun pair => angularFlux source wf site full kind shape pair *
      Q (recoverOriginalCutPair source wf S d (pair.2, N pair))
  let G : Definition73AllEdgeRealAssociatedVariables d (Free) → ℝ≥0∞ :=
    fun state => ∫⁻ next, Q (recoverOriginalCutPair source wf S d (state, next))
      ∂retainedFixedTopKernel scheduleB fixedPath pB epsilon (copiedTop source wf site full state)
  have hN : Measurable N :=
    measurable_nativeState source wf site full kind shape schedule first presentations epsilon
  have hF : Measurable F :=
    (measurable_angularFlux source wf site full kind shape).mul
      (hQ.comp ((measurable_recoverOriginalCutPair source wf S d).comp
        (measurable_snd.prodMk hN)))
  have normalized : E * C = 1 := fixed_factor_mul_surface source wf site shape d he
  have angular_eq :
      (fun state => ∫⁻ theta, F (theta, state) ∂angularMeasure d) =ᵐ[mu]
        (fun state => E * G state) := by
    filter_upwards [ae_freeSource_copied_first_anchor source wf site full kind shape
      schedule first presentations epsilon] with state anchors
    let firstTop := firstFixedTop source wf site full kind shape schedule first presentations atom
    have hQstate : Measurable
        (fun next : Definition73AllEdgeRealAssociatedVariables d (Fixed) =>
          Q (recoverOriginalCutPair source wf S d (state, next))) :=
      hQ.comp ((measurable_recoverOriginalCutPair source wf S d).comp
        (measurable_const.prodMk measurable_id))
    have localLaw := ActualTopCAngularVariables.lintegral_retainedFixedTopKernel_C_original_angular
      hd scheduleB fixedPath pB one
      (ActualTopCNativeGeometry.topShape source wf site full kind shape presentations atom)
      (ActualTopCNativeGeometry.fixedShape source wf site full kind shape schedule first presentations atom)
      (fixed_kind source wf site kind atom) he (copiedTop source wf site full state) hQstate
    change E * G state = ∫⁻ theta : AngularVariables d,
      ActualTopCAngularVariables.flux (copiedTop source wf site full state firstTop) theta *
        Q (recoverOriginalCutPair source wf S d (state, N (theta, state)))
        ∂angularMeasure d at localLaw
    apply Eq.symm
    apply localLaw.trans
    apply lintegral_congr
    intro theta
    have fluxRead : ActualTopCAngularVariables.flux
        (copiedTop source wf site full state firstTop) theta =
          angularFlux source wf site full kind shape (theta, state) := by
      rw [anchors atom]
      rfl
    exact congrArg (fun coefficient : ℝ≥0∞ => coefficient *
      Q (recoverOriginalCutPair source wf S d (state, N (theta, state)))) fluxRead
  calc
    _ = C * ∫⁻ theta : AngularVariables d, ∫⁻ state, F (theta, state) ∂mu
        ∂angularMeasure d :=
      lintegral_original_eq_angular_native source wf site full kind shape schedule first
        presentations originalSchedule originalPresentations hd he hQ
    _ = C * ∫⁻ state, ∫⁻ theta : AngularVariables d, F (theta, state)
        ∂angularMeasure d ∂mu :=
      congrArg (fun value : ℝ≥0∞ => C * value) (lintegral_lintegral_swap hF.aemeasurable)
    _ = C * ∫⁻ state, E * G state ∂mu :=
      congrArg (fun value : ℝ≥0∞ => C * value) (lintegral_congr_ae angular_eq)
    _ = C * (E * ∫⁻ state, G state ∂mu) :=
      congrArg (fun value : ℝ≥0∞ => C * value)
        (lintegral_const_mul' E G ENNReal.ofReal_ne_top)
    _ = _ := by
      rw [← mul_assoc, mul_comm C E, normalized, one_mul]

end

end Boltzmann.Molecule.ActualTopCNativeSource
