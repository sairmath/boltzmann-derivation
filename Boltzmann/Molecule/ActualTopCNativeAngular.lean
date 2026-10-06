module

public import Boltzmann.Molecule.ActualTopCFixedState
public import Boltzmann.Molecule.ActualTopCWeightedReadback
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery

/-!
# Actual top-C source through its native retained-TOP decoder

The same complete original Q is recovered from the actual free raw state
and the independently defined native fixed-top decoder. C2288's exact
weighted source and C2287/C2290's actual complete readers discharge the
source/state matching premises; one flux, original radius and signed clocks
remain. This is the immediate native TOP kernel consumer input for (9.65).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCNativeAngular

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open GeneralCutRawStateRecovery RetainedFixedTopDisintegration
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeRawAngular
open ActualTopCWeightedSupport ActualNormalCFreeReadback ActualNormalCFixedReadback
open ActualTopCWeightedReadback ActualTopCCopiedAnchor ActualTopCNativeGeometry
open ActualNormalCNativeState ActualTopCFixedState ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S false)

/-- Joint measurability of the actual copied top tuple, without any
regular-support restriction or new supplied boundary function. -/
theorem measurable_copiedTop (full : source.IsFull) {d : ℕ} :
    Measurable (copiedTop source wf site full (d := d)) := by
  have hp : Measurable (copiedParameters source wf site full (d := d)) :=
    (measurable_generalCutOutputFixedParameters source wf S d false).comp
      ((measurable_generalCutAnchoredParameters source wf S d
        (ReviewerP814MixedTwoNativeInsertion.full_original_fixed source full d)).comp
        (((measurable_definition73RestrictStarPhase d (Free)).comp measurable_fst).prodMk
          measurable_snd))
  exact measurable_pi_lambda _ fun edge => (measurable_pi_apply _).comp hp

/-- Joint measurability of the literal retained-TOP decoder with the
actual copied tuple and genuine reverse-C output. -/
theorem measurable_nativeState
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measurable (nativeState source wf site full kind shape (d := d)
      schedule first presentations epsilon) := by
  let X := AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free)
  let scheduleB := nativeSchedule source wf site
  let index : Fin (Fixed).atomCount := ⟨0, by rw [fixed_one source wf site shape]; decide⟩
  let P := nativePresentations source wf site full kind shape presentations
  let owners := actualBottomOwnerPair scheduleB P index
  let firstTop := firstFixedTop source wf site full kind shape schedule first presentations
    (scheduleB.atomAt index)
  let fixed : X → FixedTopPhase d (Fixed) := fun pair => copiedTop source wf site full pair.2
  let anchor : X → PhasePoint d := fun pair => fixed pair firstTop
  let partner : X → PhasePoint d := fun pair =>
    ActualTopCAngularVariables.partner epsilon (anchor pair) pair.1
  let output := fun pair : X => definition73SerialOutput .C epsilon
    (pair.1.1, (anchor pair, partner pair))
  have hfixed : Measurable fixed :=
    (measurable_copiedTop source wf site full).comp measurable_snd
  have hanchor : Measurable anchor := (measurable_pi_apply firstTop).comp hfixed
  have htime : Measurable (fun pair : X => pair.1.1) := measurable_fst.fst
  have hvelocity : Measurable (fun pair : X => (pair.1.2.2 : Velocity d)) := measurable_fst.snd.snd
  have hnormal : Measurable (fun pair : X => (pair.1.2.1 : Velocity d)) :=
    measurable_subtype_coe.comp measurable_fst.snd.fst
  have hrelative : Measurable (fun pair : X => (anchor pair).2 - pair.1.2.2) :=
    hanchor.snd.sub hvelocity
  have hposition : Measurable (fun pair : X => (partner pair).1) :=
    (hanchor.fst.add (htime.smul hrelative)).add (hnormal.const_smul epsilon)
  have hpartner : Measurable partner := hposition.prodMk hvelocity
  have houtput : Measurable output :=
    (continuous_definition73SerialOutput .C epsilon).measurable.comp
      (htime.prodMk (hanchor.prodMk hpartner))
  let top := fun pair : X => (topSplit fixedPath).symm
    (fixed pair, fun _ : ComplementTopLine fixedPath => partner pair)
  have htop : Measurable top := (topSplit fixedPath).symm.measurable.comp
    (hfixed.prodMk (measurable_pi_lambda _ fun _ => hpartner))
  have hlines : Measurable (fun pair : X =>
      Function.update (Function.update (top pair) owners.1 (output pair).1)
        owners.2 (output pair).2) := by fun_prop
  change Measurable (fun pair : X =>
    terminalRawChart scheduleB fixedPath P index (fixed_one source wf site shape).symm
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory fixedPath
          (Function.update (Function.update (top pair) owners.1 (output pair).1)
            owners.2 (output pair).2),
          ((anchor pair, partner pair), pair.1.1))))
  exact (terminalRawChart scheduleB fixedPath P index
      (fixed_one source wf site shape).symm).measurable.comp
    ((measurable_definition73GrowingHistoryAppend (d := d) 0).comp
      (((measurable_backwardZeroHistory (d := d) fixedPath).comp hlines).prodMk
        ((hanchor.prodMk hpartner).prodMk htime)))

/-- The complete actual fixed reader equals the native TOP decoder only
on the established original diagonal of this same weighted source. -/
theorem ae_weightedSource_fixedState_native
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ pair ∂weightedSource source wf site full kind shape (d := d) schedule presentations epsilon,
      actualFixedReader source wf site
        (restoration source wf site full kind shape schedule first presentations epsilon pair) =
      nativeState source wf site full kind shape schedule first presentations epsilon pair := by
  filter_upwards [ae_weightedSource_originalAffectedBondDiagonal source wf site full kind shape
    schedule first presentations hd he] with pair diagonal
  exact ActualTopCFixedState.actualFixedReader_restore_of_diagonal source wf site full kind shape
    schedule first presentations epsilon pair diagonal

/-- The SAME complete original source is evaluated through the actual
free child and its native fixed C local update. Both cut-reader and native
state matching premises are discharged internally on the genuine weighted
source. The arbitrary complete Q retains every event, phase and signed time. -/
theorem lintegral_original_eq_angular_native
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state
      ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ theta : AngularVariables d, ∫⁻ state,
          angularFlux source wf site full kind shape (theta, state) *
            Q (recoverOriginalCutPair source wf S d
              (state, nativeState source wf site full kind shape
                schedule first presentations epsilon (theta, state)))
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
  let R := restoration source wf site full kind shape (d := d) schedule first presentations epsilon
  let N := nativeState source wf site full kind shape (d := d)
    schedule first presentations epsilon
  let T := fun pair : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free) =>
    Q (recoverOriginalCutPair source wf S d (pair.2, N pair))
  have hR : Measurable R :=
    measurable_restoration source wf site full kind shape schedule first presentations epsilon
  have hN : Measurable N :=
    measurable_nativeState source wf site full kind shape schedule first presentations epsilon
  have hT : Measurable T := hQ.comp
    ((measurable_recoverOriginalCutPair source wf S d).comp (measurable_snd.prodMk hN))
  have hflux := measurable_angularFlux source wf site full kind shape (d := d)
  have recovered :
      (fun pair => Q (R pair)) =ᵐ[weightedSource source wf site full kind shape
        (d := d) schedule presentations epsilon] T := by
    filter_upwards [ae_weightedSource_actualFreeReader source wf site full kind shape
      schedule first presentations hd he,
      ae_weightedSource_fixedState_native source wf site full kind shape
        schedule first presentations hd he] with pair freeRead nativeRead
    have read := recoverOriginalCutPair_read source wf S d (R pair)
    change recoverOriginalCutPair source wf S d
      (actualFreeReader source wf site (R pair), actualFixedReader source wf site (R pair)) =
        R pair at read
    rw [freeRead, nativeRead] at read
    exact congrArg Q read.symm
  calc
    _ = ∫⁻ pair, Q (R pair)
        ∂weightedSource source wf site full kind shape schedule presentations epsilon := by
      rw [← weightedSource_map_restoration source wf site full kind shape schedule first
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

end Boltzmann.Molecule.ActualTopCNativeAngular
