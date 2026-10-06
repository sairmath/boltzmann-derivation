module

public import Boltzmann.Molecule.ActualNormalCNativeState
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery

/-!
# Actual bottom-C angular source through its native fixed-child update

The complete original test now consumes the actual free raw state and the
native retained-bottom local C update at the genuine copied fixed tuple.
The complete original state is recovered by the existing actual cut-pair
reader. Its equality with the original restoration is proved on the SAME
single-flux weighted source, using both actual child readbacks, not supplied
as a matching hypothesis. Tonelli retains the angular variable outside the
actual free source, the original surface scalar, signed clocks and full Q.

The remaining local-kernel consumer must align the copied anchor and raw
anchor under the OWN free source before using its angular formula. No
pointwise equality of those distinct raw coordinates is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCNativeAngular

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open GeneralCutRawStateRecovery RetainedFixedBottomDisintegration
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeRawAngular
open ActualNormalCWeightedSupport ActualNormalCFreeReadback ActualNormalCFixedReadback
open ActualNormalCNativeState ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)

/-- Joint measurability of the actual copied bottom tuple, without any
regular-support restriction or new supplied boundary function. -/
theorem measurable_copiedBottom (full : source.IsFull) {d : ℕ} :
    Measurable (copiedBottom source wf site full (d := d)) := by
  have hp : Measurable (copiedParameters source wf site full (d := d)) :=
    (measurable_generalCutOutputFixedParameters source wf S d false).comp
      ((measurable_generalCutAnchoredParameters source wf S d
        (ReviewerP814MixedTwoNativeInsertion.full_original_fixed source full d)).comp
        (((measurable_definition73RestrictStarPhase d (Free)).comp measurable_fst).prodMk
          measurable_snd))
  exact measurable_pi_lambda _ fun edge => (measurable_pi_apply _).comp hp

/-- The actual complete native C update is jointly measurable in the
actual retained state and all three original angular coordinates. -/
theorem measurable_nativeState
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (atom : (Fixed).Atom) :
    Measurable (nativeState source wf site full kind shape (d := d)
      schedule last presentations epsilon atom) := by
  let X := AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free)
  let first := firstFixedBottom source wf site full kind shape schedule last presentations atom
  let anchor : X → PhasePoint d := fun pair => copiedBottom source wf site full pair.2 first
  let partner : X → PhasePoint d := fun pair =>
    ((anchor pair).1 + pair.1.1 • ((anchor pair).2 - pair.1.2.2) -
      epsilon • (pair.1.2.1 : Velocity d), pair.1.2.2)
  have hfixed : Measurable (fun pair : X => copiedBottom source wf site full pair.2) :=
    (measurable_copiedBottom source wf site full).comp measurable_snd
  have hanchor : Measurable anchor := (measurable_pi_apply first).comp hfixed
  have htime : Measurable (fun pair : X => pair.1.1) := measurable_fst.fst
  have hvelocity : Measurable (fun pair : X => (pair.1.2.2 : Velocity d)) :=
    measurable_fst.snd.snd
  have hnormal : Measurable (fun pair : X => (pair.1.2.1 : Velocity d)) :=
    measurable_subtype_coe.comp measurable_fst.snd.fst
  have hrelative : Measurable (fun pair : X => (anchor pair).2 - pair.1.2.2) :=
    hanchor.snd.sub hvelocity
  have hposition : Measurable (fun pair : X => (partner pair).1) :=
    (hanchor.fst.add (htime.smul hrelative)).sub (hnormal.const_smul epsilon)
  have hpartner : Measurable partner := hposition.prodMk hvelocity
  have hseed : Measurable (fun pair : X =>
      definition73BottomSeed ((bottomSplit d (Fixed)).symm
        (copiedBottom source wf site full pair.2,
          fun _ : ComplementBottomEdge (Fixed) => partner pair))) :=
    measurable_definition73BottomSeed.comp ((bottomSplit d (Fixed)).symm.measurable.comp
      (hfixed.prodMk (measurable_pi_lambda _ fun _ => hpartner)))
  have houtput : Measurable (fun pair : X =>
      (definition73SerialOutput ((Fixed).atomKind atom) epsilon
        (pair.1.1, (anchor pair, partner pair)), pair.1.1)) :=
    ((continuous_definition73SerialOutput ((Fixed).atomKind atom) epsilon).measurable.comp
      (htime.prodMk (hanchor.prodMk hpartner))).prodMk htime
  exact (nativePresentations source wf site full kind shape presentations atom).measurable_updateAllEdgePhaseTimeState.comp
    (hseed.prodMk houtput)

/-- The SAME complete original source is evaluated through the actual
free child and its native fixed C local update. Both cut-reader and native
state matching premises are discharged internally on the genuine weighted
source. The arbitrary complete Q retains every event, phase and signed time. -/
theorem lintegral_original_eq_angular_native
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (atom : (Fixed).Atom)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state
      ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ theta : AngularVariables d, ∫⁻ state,
          angularFlux source wf site full kind shape (theta, state) *
            Q (recoverOriginalCutPair source wf S d
              (state, nativeState source wf site full kind shape
                schedule last presentations epsilon atom (theta, state)))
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
  let R := restoration source wf site full kind shape (d := d) schedule last presentations epsilon
  let N := nativeState source wf site full kind shape (d := d)
    schedule last presentations epsilon atom
  let T := fun pair : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free) =>
    Q (recoverOriginalCutPair source wf S d (pair.2, N pair))
  have hR : Measurable R :=
    measurable_restoration source wf site full kind shape schedule last presentations epsilon
  have hN : Measurable N :=
    measurable_nativeState source wf site full kind shape schedule last presentations epsilon atom
  have hT : Measurable T := hQ.comp
    ((measurable_recoverOriginalCutPair source wf S d).comp (measurable_snd.prodMk hN))
  have hflux := measurable_angularFlux source wf site full kind shape (d := d)
  have recovered :
      (fun pair => Q (R pair)) =ᵐ[weightedSource source wf site full kind shape
        (d := d) schedule presentations epsilon] T := by
    filter_upwards [ae_weightedSource_actualFreeReader source wf site full kind shape
      schedule last presentations hd he,
      ae_weightedSource_fixedState_native source wf site full kind shape
        schedule last presentations hd he] with pair freeRead nativeRead
    have read := recoverOriginalCutPair_read source wf S d (R pair)
    change recoverOriginalCutPair source wf S d
      (actualFreeReader source wf site (R pair), actualFixedReader source wf site (R pair)) =
        R pair at read
    rw [freeRead, nativeRead atom] at read
    exact congrArg Q read.symm
  calc
    _ = ∫⁻ pair, Q (R pair)
        ∂weightedSource source wf site full kind shape schedule presentations epsilon := by
      rw [← weightedSource_map_restoration source wf site full kind shape schedule last
        presentations originalSchedule originalPresentations hd he]
      exact lintegral_map hQ hR
    _ = ∫⁻ pair, T pair
        ∂weightedSource source wf site full kind shape schedule presentations epsilon :=
      lintegral_congr_ae recovered
    _ = ∫⁻ pair, (ENNReal.ofReal (epsilon ^ (d - 1)) *
          angularFlux source wf site full kind shape pair) * T pair
          ∂(angularMeasure d).prod mu :=
      lintegral_withDensity_eq_lintegral_mul _ (measurable_const.mul hflux) hT
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ pair, angularFlux source wf site full kind shape pair * T pair
          ∂(angularMeasure d).prod mu := by
      simp only [mul_assoc]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
      (lintegral_prod _ (hflux.mul hT).aemeasurable)

end

end Boltzmann.Molecule.ActualNormalCNativeAngular
