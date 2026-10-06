module

public import Boltzmann.Molecule.ActualTopCAngularOuter
public import Boltzmann.Molecule.ActualMixedTwoAnchorReadback
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Original support on the actual top-first C weighted angular source

The angular/free product carries one actual incoming flux and the original
radius factor. C829 identifies its restoration pushforward with the whole
original regular source for every measurable complete Q. Only this exact
map identity is used to pull original contact and affected-bond diagonal
support back; no unweighted AE assertion or source equality is assumed.
The next complete free/fixed raw readback and native TOP consumers need
this weighted support. This file does not assume or claim those readers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCWeightedSupport

open Classical MeasureTheory
open RawIncidence.OvSegment GeneralCutPhaseReader GeneralCutRegularContactSupport
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral GeneralCutOriginalFactors
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeRawAngular
open ActualTopCAngularOuter ActualNormalThreeAngularChart
open scoped ENNReal InnerProductSpace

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
  ActualTopCAngularVariables.flux
    (ActualTopCSourceAngular.rawAnchor source wf site full kind shape pair.2) pair.1

theorem measurable_angularFlux (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ} :
    Measurable (angularFlux source wf site full kind shape (d := d)) := by
  let A := AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free)
  have hanchor : Measurable (fun pair : A =>
      ActualTopCSourceAngular.rawAnchor source wf site full kind shape pair.2) :=
    (ActualTopCSourceAngular.measurable_rawAnchor source wf site full kind shape).comp
      (f := fun pair : A => pair.2) measurable_snd
  have hnormal : Measurable (fun pair : A => (pair.1.2.1 : Velocity d)) :=
    measurable_subtype_coe.comp
      (f := fun pair : A => pair.1.2.1) measurable_fst.snd.fst
  have hinner : Measurable (fun pair : A =>
      (⟪(ActualTopCSourceAngular.rawAnchor source wf site full kind shape pair.2).2 -
        pair.1.2.2, (pair.1.2.1 : Velocity d)⟫_ℝ : ℝ)) :=
    (hanchor.snd.sub measurable_fst.snd.snd).inner hnormal
  exact ENNReal.measurable_ofReal.comp
    (f := fun pair : A => -min
      (⟪(ActualTopCSourceAngular.rawAnchor source wf site full kind shape pair.2).2 -
        pair.1.2.2, (pair.1.2.1 : Velocity d)⟫_ℝ) 0)
    (hinner.min measurable_const).neg

/-- C2280 restoration with the SAME explicit chosen source family, on
the angular-outer product carrier. No cut or source alignment is assumed. -/
def restoration (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (pair : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free)) :
    Definition73AllEdgeRealAssociatedVariables d (M) :=
  ActualTopCSourceAngular.restore source wf site full kind shape schedule first
    (chosenPresentations source wf site full kind shape presentations) epsilon
    pair.2 pair.1

theorem measurable_restoration (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measurable (restoration source wf site full kind shape (d := d)
      schedule first presentations epsilon) := by
  let A := AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free)
  exact (ActualTopCAngularOuter.measurable_restore source wf site full kind shape
    schedule first (chosenPresentations source wf site full kind shape presentations) epsilon).comp
    (f := fun pair : A => (pair.2, pair.1)) (measurable_snd.prodMk measurable_fst)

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

/-- Integration under the actual weighted source is exactly the C2281
angular-outer integral. No probability or finite-total-mass assertion is used. -/
theorem lintegral_weightedSource
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ pair, Q (restoration source wf site full kind shape schedule first presentations epsilon pair)
      ∂weightedSource source wf site full kind shape schedule presentations epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ theta : AngularVariables d, ∫⁻ state,
          angularFlux source wf site full kind shape (theta, state) *
            Q (restoration source wf site full kind shape schedule first presentations epsilon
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
  let R := restoration source wf site full kind shape (d := d) schedule first presentations epsilon
  have hR : Measurable R :=
    measurable_restoration source wf site full kind shape schedule first presentations epsilon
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
The original schedule/family may be arbitrary caller choices: C2281 uses
the existing construction-independence theorem to reconcile them with the
chosen restoration family, not an assumed alignment equation. -/
theorem weightedSource_map_restoration
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    (weightedSource source wf site full kind shape (d := d) schedule presentations epsilon).map
      (restoration source wf site full kind shape schedule first presentations epsilon) =
      originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon := by
  apply Measure.ext_of_lintegral
  intro Q hQ
  rw [lintegral_map hQ
    (measurable_restoration source wf site full kind shape schedule first presentations epsilon),
    lintegral_weightedSource source wf site full kind shape schedule first presentations epsilon hQ]
  exact (lintegral_original_eq_angular_free source wf site full kind shape
    schedule first presentations originalSchedule originalPresentations
    (freeSchedule source wf site schedule)
    (freePresentations source wf site
      (chosenPresentations source wf site full kind shape presentations)) hd he hQ).symm

/-- Genuine original all-atom regular-contact support is pulled back ONLY
after identifying the same weighted source's restoration pushforward. -/
theorem ae_weightedSource_regularContact
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ pair ∂weightedSource source wf site full kind shape (d := d) schedule presentations epsilon,
      ∀ atom : (M).Atom,
        restoration source wf site full kind shape schedule first presentations epsilon pair ∈
          (originalPresentations atom).definition73RegularContactStateSet epsilon := by
  have support := originalSchedule.ae_definition73ScheduledRegularJointMeasure_contact
    (d := d) wf.linePathWellFormed originalPresentations epsilon
  rw [← weightedSource_map_restoration source wf site full kind shape schedule first
    presentations originalSchedule originalPresentations hd he] at support
  exact ae_of_ae_map
    (measurable_restoration source wf site full kind shape schedule first presentations epsilon).aemeasurable
      support

/-- The existing affected-bond diagonal, now justified under this SAME
weighted angular/free source. Mixed C/O complements are retained. -/
theorem ae_weightedSource_originalAffectedBondDiagonal
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ pair ∂weightedSource source wf site full kind shape (d := d) schedule presentations epsilon,
      OriginalAffectedBondDiagonal wf.linePathWellFormed S d
        (restoration source wf site full kind shape schedule first presentations epsilon pair).1 := by
  filter_upwards [ae_weightedSource_regularContact source wf site full kind shape
    schedule first presentations schedule presentations hd he] with pair regular
  exact originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed S d
    presentations epsilon
    (restoration source wf site full kind shape schedule first presentations epsilon pair) regular

end

end Boltzmann.Molecule.ActualTopCWeightedSupport
