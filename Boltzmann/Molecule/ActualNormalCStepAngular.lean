module

public import Boltzmann.Molecule.ActualMixedNormalAngularPrefix

/-!
# Actual normal-C angular step for dependent mixed selection

Expose the existing FIRST/TOP and LAST/BOTTOM angular producers at the
same geometric sum used by the kept native C step. The complete restoration
and one flux read the current free state. This small dispatch serves the
selected-C constructor between genuinely kept native operators; it does
not repeat the one-atom angular or source proofs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCStepAngular

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNativeFreeSpine ActualMixedNormalAngularPrefix
open ActualNormalCSourceReadback ActualNormalCBottomAngular
open ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
  (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
  (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
    Finset.univ Finset.univ)

local notation "A" => generalCutOutputData source wf (Finset.univ.erase site) true
local notation "awf" => generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true
local notation "P" => chosenPresentations source wf site full kind shape (canonicalFamily wf)

/-- SAME actual signed-time restoration and C scattering on either
geometrically proved fixed side. -/
def restore (geometry : CGeometry source site) {d : ℕ} (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (theta : AngularVariables d) : Definition73AllEdgeRealAssociatedVariables d source.incidence :=
  match geometry with
  | .inl first => ActualTopCSourceAngular.restore source wf site full kind shape
      first.val first.property P epsilon state theta
  | .inr last => ActualNormalCFreeRawAngular.restore source wf site full kind shape
      last.val last.property P epsilon state theta.1 theta.2.1 theta.2.2

/-- One flux, evaluated at the current actual free-state anchor. -/
def flux (geometry : CGeometry source site) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (theta : AngularVariables d) : ℝ≥0∞ :=
  match geometry with
  | .inl _ => ActualTopCAngularVariables.flux
      (ActualTopCSourceAngular.rawAnchor source wf site full kind shape state) theta
  | .inr _ => ActualNormalCFreeRawAngular.incomingFlux source wf site full kind shape
      state theta.2.1 theta.2.2

theorem flux_ne_top (geometry : CGeometry source site) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (theta : AngularVariables d) :
    flux source wf site full kind shape geometry state theta ≠ ∞ := by
  cases geometry <;> exact ENNReal.ofReal_ne_top

theorem measurable_restore (geometry : CGeometry source site) {d : ℕ} (epsilon : ℝ) :
    Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d (A).incidence ×
      AngularVariables d => restore source wf site full kind shape geometry epsilon pair.1 pair.2) := by
  cases geometry with
  | inl first =>
      exact ActualTopCAngularOuter.measurable_restore source wf site full kind shape
        first.val first.property P epsilon
  | inr last =>
      exact (ActualNormalCFreeRawAngular.measurable_restore source wf site full kind shape
        last.val last.property P epsilon).comp
        (f := fun pair : Definition73AllEdgeRealAssociatedVariables d (A).incidence ×
          AngularVariables d => (((pair.1, pair.2.1), pair.2.2.1), pair.2.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd.fst |>.prodMk
          measurable_snd.snd.snd)

theorem measurable_flux (geometry : CGeometry source site) {d : ℕ} :
    Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d (A).incidence ×
      AngularVariables d => flux source wf site full kind shape geometry pair.1 pair.2) := by
  cases geometry with
  | inl first =>
      simpa only [flux, mul_one] using
        (ActualTopCAngularOuter.measurable_productTest source wf site full kind shape (d := d)
          first.val first.property P (0 : ℝ) (Q := fun _ => (1 : ℝ≥0∞)) measurable_const)
  | inr last =>
      simpa only [flux, mul_one] using
        (ActualNormalCAngularOuter.measurable_productTest source wf site full kind shape (d := d)
          last.val last.property P (0 : ℝ) (Q := fun _ => (1 : ℝ≥0∞)) measurable_const)

/-- The actual source identity needed at a selected C node. It retains
the whole original Q, the actual free source and the original surface
scalar; normal-three epsilon normalization is a separate existing identity. -/
theorem lintegral_original_eq_angular_free
    (geometry : CGeometry source site)
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) * ∫⁻ theta, ∫⁻ state,
        flux source wf site full kind shape geometry state theta *
          Q (restore source wf site full kind shape geometry epsilon state theta)
        ∂actualSource A awf d epsilon ∂angularMeasure d := by
  cases geometry with
  | inl first =>
      exact ActualTopCAngularOuter.lintegral_original_eq_angular_free source wf site full kind shape
        first.val first.property (canonicalFamily wf) schedule presentations
        (canonicalSchedule awf) (canonicalFamily awf) hd he hQ
  | inr last =>
      exact ActualNormalCAngularOuter.lintegral_original_eq_angular_free source wf site full kind shape
        last.val last.property (canonicalFamily wf) schedule presentations
        (canonicalSchedule awf) (canonicalFamily awf) hd he hQ

end

end Boltzmann.Molecule.ActualNormalCStepAngular
