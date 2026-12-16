module

public import Boltzmann.Molecule.ActualNormalCJointReadback
public import Boltzmann.Molecule.ActualNormalCNativeSource
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral

/-!
# Bottom-C joint native source and literal free-continuation consumer

Proposition 8.18's dependent operator composition must retain the entire
free coordinate alongside the recovered original input. The existing
bottom-C marginal native law does not itself identify that joint law.
This file consumes the genuine two-variable angular source and the existing
native bottom update to construct the missing joint retained-bottom law.

Only weighted-source readback is used to replace restored original states.
The copied anchor is aligned separately on the OWN free source. The native
kernel is the independently defined retainedFixedBottomKernel evaluated at
the SAME actual copiedBottom tuple. The only normalization is the existing
positive-radius scalar identity; infinite integrals are permitted.

Scope: full parent, actual normal-C co-singleton fixed child, legal last
schedule. Original source schedule/presentations, free spectators/empty
components, original clocks and the entire joint test are retained. This
is not a general bottom fixed-tree or Proposition 8.18 closure claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReviewerP818BottomCClosureJointNative

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open GeneralCutOutputAtomKernel
open GeneralCutRawStateRecovery RetainedFixedBottomDisintegration
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeRawAngular
open ActualNormalCWeightedSupport ActualNormalCNativeState ActualNormalCNativeAngular
open ActualNormalCFreeReadback ActualNormalCFixedReadback ActualNormalCCopiedAnchor
open ActualNormalCNativeSource ActualNormalThreeAngularChart
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem angular_lintegral {d : ℕ}
    (F : AngularVariables d → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ theta, F theta ∂angularMeasure d) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        ∫⁻ velocity : Velocity d, F (time, (omega, velocity))
          ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume := by
  unfold angularMeasure
  rw [lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro time
  exact lintegral_prod _ (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S false)

private theorem measurable_actualFreeReader {d : ℕ} :
    Measurable (actualFreeReader source wf site (d := d)) :=
  (measurable_generalCutOutputState source wf S true).comp
    (measurable_generalCutOriginalState wf.linePathWellFormed
      wf.parentAcyclic S d)

/-- Complete joint source law at the SAME actual copied bottom tuple. The
test can depend on all free variables and all original variables together. -/
theorem lintegral_original_joint_eq_free_retained
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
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
      ∂retainedFixedBottomKernel (nativeSchedule source wf site)
        (nativePresentations source wf site full kind shape presentations) epsilon
        (copiedBottom source wf site full state)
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
    schedule last presentations epsilon
  let N := nativeState source wf site full kind shape (d := d)
    schedule last presentations epsilon atom
  let T := fun pair : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free) =>
    Q (pair.2, recoverOriginalCutPair source wf S d (pair.2, N pair))
  let F := fun pair : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free) =>
    angularFlux source wf site full kind shape pair * T pair
  let G := fun state : Definition73AllEdgeRealAssociatedVariables d (Free) =>
    ∫⁻ next, Q (state, recoverOriginalCutPair source wf S d (state, next))
      ∂retainedFixedBottomKernel scheduleB pB epsilon (copiedBottom source wf site full state)
  have hN : Measurable N :=
    measurable_nativeState source wf site full kind shape schedule last presentations epsilon atom
  have hR : Measurable R :=
    measurable_restoration source wf site full kind shape schedule last presentations epsilon
  have hT : Measurable T := hQ.comp
    (measurable_snd.prodMk ((measurable_recoverOriginalCutPair source wf S d).comp
      (measurable_snd.prodMk hN)))
  have hflux := measurable_angularFlux source wf site full kind shape (d := d)
  have hF : Measurable F := hflux.mul hT
  have recovered : (fun pair => Q (pair.2, R pair)) =ᵐ[
      weightedSource source wf site full kind shape (d := d) schedule presentations epsilon] T := by
    filter_upwards [ae_weightedSource_actualFreeReader source wf site full kind shape
      schedule last presentations hd he,
      ae_weightedSource_fixedState_native source wf site full kind shape
        schedule last presentations hd he] with pair freeRead nativeRead
    have read := recoverOriginalCutPair_read source wf S d (R pair)
    change recoverOriginalCutPair source wf S d
      (actualFreeReader source wf site (R pair), actualFixedReader source wf site (R pair)) =
        R pair at read
    rw [freeRead, nativeRead atom] at read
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
  have normalized : E * C = 1 :=
    ActualOneFixedBottomNormalization.ofReal_associatedEpsilonFactor_mul_surfaceScalar
      scheduleB pB (fixed_one source wf site shape) fixedPath
      (bottomShape source wf site full kind shape presentations atom)
      (fixedShape source wf site full kind shape schedule last presentations atom) he
  have localLaw : (fun state => ∫⁻ theta, F (theta, state) ∂angularMeasure d) =ᵐ[mu]
      (fun state => E * G state) := by
    filter_upwards [ae_freeSource_copied_first_anchor source wf site full kind shape
      schedule last presentations epsilon] with state anchors
    let firstBottom :=
      firstFixedBottom source wf site full kind shape schedule last presentations atom
    have hQstate : Measurable (fun next : Definition73AllEdgeRealAssociatedVariables d (Fixed) =>
        Q (state, recoverOriginalCutPair source wf S d (state, next))) :=
      hQ.comp (measurable_const.prodMk ((measurable_recoverOriginalCutPair source wf S d).comp
        (measurable_const.prodMk measurable_id)))
    have law := ActualOneFixedBottomAngular.lintegral_retainedFixedBottomKernel_normalized_angular
      hd scheduleB fixedPath pB (fixed_one source wf site shape)
      (bottomShape source wf site full kind shape presentations atom)
      (fixedShape source wf site full kind shape schedule last presentations atom)
      he (copiedBottom source wf site full state) hQstate
    change E * G state =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        ENNReal.ofReal (-min
          (⟪(copiedBottom source wf site full state firstBottom).2 - velocity,
            (omega : Velocity d)⟫_ℝ) 0) *
          Q (state, recoverOriginalCutPair source wf S d
            (state, N ((time, (omega, velocity)), state)))
          ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume at law
    have fluxRead (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
        ENNReal.ofReal (-min
          (⟪(copiedBottom source wf site full state firstBottom).2 - velocity,
            (omega : Velocity d)⟫_ℝ) 0) =
          angularFlux source wf site full kind shape ((time, (omega, velocity)), state) := by
      rw [anchors atom]
      rfl
    have converted : E * G state =
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          F ((time, (omega, velocity)), state)
          ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume := by
      apply law.trans
      apply lintegral_congr
      intro time
      apply lintegral_congr
      intro omega
      apply lintegral_congr
      intro velocity
      exact congrArg (fun coefficient : ℝ≥0∞ => coefficient *
        Q (state, recoverOriginalCutPair source wf S d
          (state, N ((time, (omega, velocity)), state)))) (fluxRead time omega velocity)
    have hFstate : Measurable (fun theta : AngularVariables d => F (theta, state)) :=
      hF.comp (f := fun theta : AngularVariables d => (theta, state))
        (measurable_id.prodMk measurable_const)
    exact (angular_lintegral (fun theta => F (theta, state)) hFstate).trans converted.symm
  calc
    _ = C * ∫⁻ theta : AngularVariables d, ∫⁻ state,
        angularFlux source wf site full kind shape (theta, state) * Q (state, R (theta, state))
          ∂mu ∂angularMeasure d :=
      ActualNormalCJointReadback.lintegral_original_eq_bottom_angular_joint source wf site full kind shape
        schedule last presentations originalSchedule originalPresentations hd he hQ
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
      rw [← mul_assoc, mul_comm C E, normalized, one_mul]

/-- Actual equation-(7.8) input with its original event, multiplied by an
arbitrary measurable observation of the actual free raw state. This
consumer needs the joint law above: a marginal equality for Q(original)
cannot replace the free readback inside the retained kernel by itself.
The original associated epsilon factor, full signed-clock zero extension,
event and initial-link factor are retained without normalization of an
integral. The free observation is evaluated on the SAME free integration
variable on the right. -/
theorem literal_indicator_mul_free_eq_free_retained
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling (M)) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ} (he : 0 < epsilon)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d (M)))
    (hevent : MeasurableSet event)
    (freeObservation : Definition73AllEdgeRealAssociatedVariables d (Free) → ℝ≥0∞)
    (hFreeObservation : Measurable freeObservation) :
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let originalQ := event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
    originalSchedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
        originalPresentations epsilon
        (fun input =>
          freeObservation (actualFreeReader source wf site (chart input)) * originalQ input) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) *
        ∫⁻ state, ∫⁻ next,
          freeObservation state * originalQ
            (chart.symm (recoverOriginalCutPair source wf S d (state, next)))
          ∂retainedFixedBottomKernel (nativeSchedule source wf site)
            (nativePresentations source wf site full kind shape presentations) epsilon
            (copiedBottom source wf site full state)
          ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
            (freePresentations source wf site
              (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  intro chart originalQ
  let jointQ := fun pair : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73AllEdgeRealAssociatedVariables d (M) =>
    freeObservation pair.1 * originalQ (chart.symm pair.2)
  have originalMeasurable : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          full lowest labels tau fA initialLinks))).indicator hevent
  have jointMeasurable : Measurable jointQ :=
    (hFreeObservation.comp measurable_fst).mul
      (originalMeasurable.comp (chart.symm.measurable.comp measurable_snd))
  have fullMeasurable : Measurable (fun original :
      Definition73AllEdgeRealAssociatedVariables d (M) =>
      jointQ (actualFreeReader source wf site original, original)) :=
    jointMeasurable.comp ((measurable_actualFreeReader source wf site).prodMk measurable_id)
  have sourcePairing :
      (∫⁻ input,
        freeObservation (actualFreeReader source wf site (chart input)) * originalQ input
        ∂originalSchedule.definition73FullRegularAssociatedMeasure full
          wf.linePathWellFormed originalPresentations epsilon) =
      ∫⁻ original, jointQ (actualFreeReader source wf site original, original)
        ∂originalSchedule.definition73ScheduledRegularJointMeasure
          originalPresentations epsilon := by
    rw [← originalSchedule.definition73FullRegularAssociatedMeasure_map_allEdge full
      wf.linePathWellFormed originalPresentations epsilon,
      lintegral_map fullMeasurable chart.measurable]
    apply lintegral_congr
    intro input
    exact congrArg
      (fun value : ℝ≥0∞ =>
        freeObservation (actualFreeReader source wf site (chart input)) * value)
      (congrArg originalQ (chart.symm_apply_apply input).symm)
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) *
    (∫⁻ input,
      freeObservation (actualFreeReader source wf site (chart input)) * originalQ input
      ∂originalSchedule.definition73FullRegularAssociatedMeasure full
        wf.linePathWellFormed originalPresentations epsilon) = _
  rw [sourcePairing]
  exact congrArg
    (fun value : ℝ≥0∞ => ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) * value)
    (lintegral_original_joint_eq_free_retained source wf site full kind shape
      schedule last presentations originalSchedule originalPresentations hd he jointMeasurable)


end
end Boltzmann.Molecule.ReviewerP818BottomCClosureJointNative
