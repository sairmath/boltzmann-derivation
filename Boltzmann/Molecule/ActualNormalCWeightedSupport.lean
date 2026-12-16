module

public import Boltzmann.Molecule.ActualNormalCAngularOuter
public import Boltzmann.Molecule.ActualNormalCFreeReadback
public import Boltzmann.Molecule.ActualMixedTwoAnchorReadback
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Genuine original support on the actual weighted C angular source

The concrete source is the actual angular product times the SAME actual
free raw regular source, with density equal to one incoming flux and the
single epsilon radius factor. Its restoration pushforward is the original
regular joint measure, proved from C2259 for every measurable full Q.
Actual construction-choice independence allows the original schedule and
presentation family to be the caller's own choices.

Only after this source identity is established do we pull genuine original
regular-contact support back. Its existing mixed-C/O affected-bond diagonal
then supplies C2260's COMPLETE actual free raw-cut readback almost everywhere.
All AE conclusions are under this weighted source, never the unweighted
ambient product. Zero-flux points are not assigned unsupported geometry.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCWeightedSupport

open Classical MeasureTheory
open RawIncidence.OvSegment GeneralCutPhaseReader GeneralCutRegularContactSupport
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral GeneralCutOriginalFactors
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeRawAngular
open ActualNormalCFreeReadback ActualNormalCAngularOuter ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)

/-- The existing single incoming flux on the actual angular/free carrier.
Its anchor line was chosen geometrically before d, epsilon and all tests. -/
def angularFlux (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (pair : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free)) : ℝ≥0∞ :=
  incomingFlux source wf site full kind shape pair.2 pair.1.2.1 pair.1.2.2

theorem measurable_angularFlux (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ} :
    Measurable (angularFlux source wf site full kind shape (d := d)) := by
  let A := AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free)
  exact (measurable_incomingFlux source wf site full kind shape (d := d)).comp
    (f := fun pair : A => (((pair.2, pair.1.1), pair.1.2.1), pair.1.2.2))
    (((measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd.fst).prodMk
      measurable_fst.snd.snd)

/-- C2257 restoration with the SAME explicit chosen source family, on
the angular-outer product carrier. No cut or source alignment is assumed. -/
def restoration (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (pair : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free)) :
    Definition73AllEdgeRealAssociatedVariables d (M) :=
  ActualNormalCFreeRawAngular.restore source wf site full kind shape schedule last
    (chosenPresentations source wf site full kind shape presentations) epsilon
    pair.2 pair.1.1 pair.1.2.1 pair.1.2.2

theorem measurable_restoration (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measurable (restoration source wf site full kind shape (d := d)
      schedule last presentations epsilon) := by
  let A := AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free)
  exact (ActualNormalCFreeRawAngular.measurable_restore source wf site full kind shape
    schedule last (chosenPresentations source wf site full kind shape presentations) epsilon).comp
    (f := fun pair : A => (((pair.2, pair.1.1), pair.1.2.1), pair.1.2.2))
    (((measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd.fst).prodMk
      measurable_fst.snd.snd)

/-- The concrete actual angular/free source WITH its single flux and
radius density. Including the constant scalar makes restoration an exact
pushforward and avoids any scalar cancellation in the support argument. -/
def weightedSource (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measure (AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free)) :=
  let P := chosenPresentations source wf site full kind shape presentations
  ((angularMeasure d).prod
    ((freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
      (freePresentations source wf site P) epsilon)).withDensity
        (fun pair => ENNReal.ofReal (epsilon ^ (d - 1)) *
          angularFlux source wf site full kind shape pair)

/-- Integration under the actual weighted source is exactly the C2259
angular-outer integral. No probability or finite-total-mass assertion is used. -/
theorem lintegral_weightedSource
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ pair, Q (restoration source wf site full kind shape schedule last presentations epsilon pair)
      ∂weightedSource source wf site full kind shape schedule presentations epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ theta : AngularVariables d, ∫⁻ state,
          angularFlux source wf site full kind shape (theta, state) *
            Q (restoration source wf site full kind shape schedule last presentations epsilon
              (theta, state))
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
  have hR : Measurable R :=
    measurable_restoration source wf site full kind shape schedule last presentations epsilon
  have hflux := measurable_angularFlux source wf site full kind shape (d := d)
  have htest : Measurable (fun pair => angularFlux source wf site full kind shape pair * Q (R pair)) :=
    hflux.mul (hQ.comp hR)
  calc
    _ = ∫⁻ pair, (ENNReal.ofReal (epsilon ^ (d - 1)) *
          angularFlux source wf site full kind shape pair) * Q (R pair)
          ∂(angularMeasure d).prod mu :=
      lintegral_withDensity_eq_lintegral_mul _ (measurable_const.mul hflux) (hQ.comp hR)
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ pair, angularFlux source wf site full kind shape pair * Q (R pair)
          ∂(angularMeasure d).prod mu := by
      simp only [mul_assoc]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
      (lintegral_prod _ htest.aemeasurable)

/-- The restored weighted source IS the actual original regular source.
The original schedule/family may be arbitrary caller choices: C2259 uses
the existing construction-independence theorem to reconcile them with the
chosen restoration family, not an assumed alignment equation. -/
theorem weightedSource_map_restoration
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    (weightedSource source wf site full kind shape (d := d) schedule presentations epsilon).map
      (restoration source wf site full kind shape schedule last presentations epsilon) =
      originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon := by
  apply Measure.ext_of_lintegral
  intro Q hQ
  rw [lintegral_map hQ
    (measurable_restoration source wf site full kind shape schedule last presentations epsilon),
    lintegral_weightedSource source wf site full kind shape schedule last presentations epsilon hQ]
  exact (lintegral_original_eq_angular_free source wf site full kind shape
    schedule last presentations originalSchedule originalPresentations
    (freeSchedule source wf site schedule)
    (freePresentations source wf site
      (chosenPresentations source wf site full kind shape presentations)) hd he hQ).symm

/-- Genuine original all-atom regular-contact support is pulled back ONLY
after identifying the same weighted source's restoration pushforward. -/
theorem ae_weightedSource_regularContact
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ pair ∂weightedSource source wf site full kind shape (d := d) schedule presentations epsilon,
      ∀ atom : (M).Atom,
        restoration source wf site full kind shape schedule last presentations epsilon pair ∈
          (originalPresentations atom).definition73RegularContactStateSet epsilon := by
  have support := originalSchedule.ae_definition73ScheduledRegularJointMeasure_contact
    (d := d) wf.linePathWellFormed originalPresentations epsilon
  rw [← weightedSource_map_restoration source wf site full kind shape schedule last
    presentations originalSchedule originalPresentations hd he] at support
  exact ae_of_ae_map
    (measurable_restoration source wf site full kind shape schedule last presentations epsilon).aemeasurable
      support

/-- The existing affected-bond diagonal, now justified under this SAME
weighted angular/free source. Mixed C/O complements are retained. -/
theorem ae_weightedSource_originalAffectedBondDiagonal
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ pair ∂weightedSource source wf site full kind shape (d := d) schedule presentations epsilon,
      OriginalAffectedBondDiagonal wf.linePathWellFormed S d
        (restoration source wf site full kind shape schedule last presentations epsilon pair).1 := by
  filter_upwards [ae_weightedSource_regularContact source wf site full kind shape
    schedule last presentations schedule presentations hd he] with pair regular
  exact originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed S d
    presentations epsilon
    (restoration source wf site full kind shape schedule last presentations epsilon pair) regular

/-- COMPLETE actual free raw-cut readback holds under the proved flux-
weighted angular source, including every empty-line coordinate and clock.
No corresponding assertion about the unweighted product is made. -/
theorem ae_weightedSource_actualFreeReader
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ pair ∂weightedSource source wf site full kind shape (d := d) schedule presentations epsilon,
      actualFreeReader source wf site
        (restoration source wf site full kind shape schedule last presentations epsilon pair) =
          pair.2 := by
  filter_upwards [ae_weightedSource_originalAffectedBondDiagonal source wf site full kind shape
    schedule last presentations hd he] with pair diagonal
  exact actualFreeReader_restore_of_diagonal source wf site full kind shape schedule last
    (chosenPresentations source wf site full kind shape presentations) epsilon
    pair.2 pair.1.1 pair.1.2.1 pair.1.2.2 diagonal

/-- The SAME complete free tuple now supplies the ACTUAL copied-fixed
tuple almost everywhere. This is the existing generic anchored theorem
applied directly to the proved weighted free readback, not a new reader
record, a duplicated anchor proof, or an O-specific source replacement. -/
theorem ae_weightedSource_copiedFixedTuple
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ pair ∂weightedSource source wf site full kind shape (d := d) schedule presentations epsilon,
      generalCutOutputFixedParameters source wf S d false
        (generalCutAnchoredParameters source wf S d
          (ReviewerP814MixedTwoNativeInsertion.full_original_fixed source full d)
          (definition73RestrictStarPhase d (Free) pair.2.1, pair.2.2)) =
        definition73RestrictFixedPhase d (Fixed)
          (generalCutOutputState source wf S false
            (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S
              (restoration source wf site full kind shape schedule last presentations epsilon pair))).1 := by
  filter_upwards [ae_weightedSource_actualFreeReader source wf site full kind shape
    schedule last presentations hd he] with pair freeRead
  exact ReviewerP814MixedTwoAnchorReadback.anchored_fixed_tuple_eq_actual_reader_of_free_readback
    source wf full S
    (restoration source wf site full kind shape schedule last presentations epsilon pair)
    pair.2 freeRead.symm

end

end Boltzmann.Molecule.ActualNormalCWeightedSupport
