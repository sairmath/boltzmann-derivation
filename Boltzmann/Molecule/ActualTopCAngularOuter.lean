module

public import Boltzmann.Molecule.ActualTopCSourceAngular
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# Actual top-C angular insertion outside the actual free raw source

The original first-C law is placed on the common signed-time, unnormalized
sphere and partner-velocity product outside the independently defined free
raw source. Joint measurability includes its current FREE BOTTOM anchor,
positive-radius partner and both true C outputs. The whole original Q and
every original clock are retained. Both source construction choices are
changed by the existing actual equality, never by an alignment premise.
This is an outer-integral consumer, not copied-fixed or native readback.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCAngularOuter

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback ActualNormalCBottomAngular
open ActualNormalThreeAngularChart ActualTopCSourceAngular
open scoped ENNReal InnerProductSpace

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S true)

/-- Joint measurability of the literal full original restoration. The
signed time and both serial-C phases are part of the actual pair decoder. -/
theorem measurable_restore
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d (Free) ×
        AngularVariables d =>
      ActualTopCSourceAngular.restore source wf site full kind shape
        schedule first presentations epsilon pair.1 pair.2) := by
  let X := Definition73AllEdgeRealAssociatedVariables d (Free) × AngularVariables d
  let anchor : X → PhasePoint d := fun pair =>
    rawAnchor source wf site full kind shape pair.1
  let second : X → PhasePoint d := fun pair =>
    ActualTopCAngularVariables.partner epsilon (anchor pair) pair.2
  have hanchor : Measurable anchor :=
    (measurable_rawAnchor source wf site full kind shape).comp
      (f := fun pair : X => pair.1) measurable_fst
  have htime : Measurable (fun pair : X => pair.2.1) := measurable_snd.fst
  have hvelocity : Measurable (fun pair : X => pair.2.2.2) := measurable_snd.snd.snd
  have hnormal : Measurable (fun pair : X => (pair.2.2.1 : Velocity d)) :=
    measurable_subtype_coe.comp
      (f := fun pair : X => pair.2.2.1) measurable_snd.snd.fst
  have hsecond : Measurable second :=
    ((hanchor.fst.add (htime.smul (hanchor.snd.sub hvelocity))).add
      (hnormal.const_smul epsilon)).prodMk hvelocity
  let output : X → PhasePoint d × PhasePoint d := fun pair =>
    definition73SerialOutput .C epsilon (pair.2.1, (anchor pair, second pair))
  have houtput : Measurable output :=
    (continuous_definition73SerialOutput .C epsilon).measurable.comp
      (f := fun pair : X => (pair.2.1, (anchor pair, second pair)))
      (htime.prodMk (hanchor.prodMk hsecond))
  exact (measurable_pairRestore source wf site full kind shape
    schedule first presentations).comp
      (f := fun pair : X => (pair.1, (second pair, (pair.2.1, output pair))))
      (measurable_fst.prodMk (hsecond.prodMk (htime.prodMk houtput)))

/-- One incoming flux times the SAME full Q is jointly measurable on
the actual free raw carrier and the common angular product. -/
theorem measurable_productTest
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d (Free) ×
        AngularVariables d =>
      ActualTopCAngularVariables.flux (rawAnchor source wf site full kind shape pair.1) pair.2 *
        Q (ActualTopCSourceAngular.restore source wf site full kind shape
          schedule first presentations epsilon pair.1 pair.2)) := by
  let X := Definition73AllEdgeRealAssociatedVariables d (Free) × AngularVariables d
  have hanchor : Measurable (fun pair : X => rawAnchor source wf site full kind shape pair.1) :=
    (measurable_rawAnchor source wf site full kind shape).comp
      (f := fun pair : X => pair.1) measurable_fst
  have hnormal : Measurable (fun pair : X => (pair.2.2.1 : Velocity d)) :=
    measurable_subtype_coe.comp
      (f := fun pair : X => pair.2.2.1) measurable_snd.snd.fst
  have hinner : Measurable (fun pair : X =>
      (⟪(rawAnchor source wf site full kind shape pair.1).2 - pair.2.2.2,
        (pair.2.2.1 : Velocity d)⟫_ℝ : ℝ)) :=
    (hanchor.snd.sub measurable_snd.snd.snd).inner hnormal
  have hflux : Measurable (fun pair : X =>
      ActualTopCAngularVariables.flux (rawAnchor source wf site full kind shape pair.1) pair.2) :=
    ENNReal.measurable_ofReal.comp
      (f := fun pair : X => -min
        (⟪(rawAnchor source wf site full kind shape pair.1).2 - pair.2.2.2,
          (pair.2.2.1 : Velocity d)⟫_ℝ) 0)
      (hinner.min measurable_const).neg
  exact hflux.mul (hQ.comp
    (f := fun pair : X => ActualTopCSourceAngular.restore source wf site full kind shape
      schedule first presentations epsilon pair.1 pair.2)
    (measurable_restore source wf site full kind shape schedule first presentations epsilon))

/-- The actual first-C source has one outer angular variable and the
caller's independently constructed free raw source. Both choice changes
are proved; the restoration still uses its actual first-C chosen chart. -/
theorem lintegral_original_eq_angular_free
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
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
        ∫⁻ theta : AngularVariables d, ∫⁻ raw,
          ActualTopCAngularVariables.flux (rawAnchor source wf site full kind shape raw) theta *
            Q (ActualTopCSourceAngular.restore source wf site full kind shape
              schedule first P epsilon raw theta)
          ∂remainingSchedule.definition73ScheduledRegularJointMeasure remainingPresentations epsilon
          ∂angularMeasure d := by
  let P := chosenPresentations source wf site full kind shape presentations
  let mu := remainingSchedule.definition73ScheduledRegularJointMeasure
    (d := d) remainingPresentations epsilon
  letI : SFinite mu := remainingSchedule.sFinite_definition73ScheduledRegularJointMeasure
    remainingPresentations epsilon
  let F : Definition73AllEdgeRealAssociatedVariables d (Free) × AngularVariables d → ℝ≥0∞ :=
    fun pair => ActualTopCAngularVariables.flux
      (rawAnchor source wf site full kind shape pair.1) pair.2 *
        Q (ActualTopCSourceAngular.restore source wf site full kind shape
          schedule first P epsilon pair.1 pair.2)
  have hF : Measurable F :=
    measurable_productTest source wf site full kind shape schedule first P epsilon hQ
  have originalChoice := originalSchedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    schedule wf.linePathWellFormed originalPresentations P epsilon (d := d)
  have freeChoice := (freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure_eq_of_choices
    remainingSchedule freePath
      (freePresentations source wf site P) remainingPresentations epsilon (d := d)
  calc
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ raw, ∫⁻ theta, F (raw, theta) ∂angularMeasure d ∂mu := by
      rw [originalChoice]
      have original := lintegral_original_eq_free_raw_angular source wf site
        full kind shape schedule first presentations hd he hQ
      dsimp only at original
      rw [freeChoice] at original
      exact original
    _ = _ := congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
      (lintegral_lintegral_swap hF.aemeasurable)

end

end Boltzmann.Molecule.ActualTopCAngularOuter
