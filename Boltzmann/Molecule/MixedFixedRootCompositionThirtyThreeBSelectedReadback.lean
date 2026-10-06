module

public import Boltzmann.Molecule.ActualSelectedAngularFreeReadback
public import Boltzmann.Molecule.ActualNormalCStepAngular
public import Boltzmann.Molecule.ActualTopCWeightedReadback
public import Boltzmann.Molecule.ActualNormalCWeightedSupport

/-!
# Selected co-spine nodes read back their free state

Locked arXiv:2408.07818v3, Definition 8.12 and Proposition 8.14 (printed
pp. 71–72) at a SELECTED node of the co-spine induction in the proof of
Proposition 8.18 (printed p. 74): a selected normal `{3}` O deletion, or a
selected normal C site in its top-first or bottom-last geometry, integrated
through its angular variables (the reordering behind (9.66), p. 87). The
restored parent state is read through the actual whole cut by
`ActualNativeKeptFreeReadback.freeReader`.

* `normalSelect_ae_freeReader`: for almost every state of the actual free
  source, the free reader of the restored parent state is that state, for
  EVERY old edge and EVERY angular variable at once. This is the existing
  `ActualSelectedAngularFreeReadback.ae_freeReader_restore` at the canonical
  schedule and presentations of the free output.
* `collisionSelect_ae_freeReader`: almost everywhere on the angular product
  with the actual free source, wherever the single incoming flux is nonzero,
  the same readback for both C geometries. These are the existing
  weighted-source readbacks (`ActualTopCWeightedReadback` and
  `ActualNormalCWeightedSupport`), with the flux density removed by
  `ae_withDensity_iff` and the free source identified with the actual one by
  construction-choice independence.
* `normalSelect_lintegral_mul_freeReader` and
  `collisionSelect_lintegral_mul_freeReader`: inside the flux-weighted
  angular integral against the actual free source, a factor read through
  the free reader of the restored state equals the same factor of the free
  state (in the normal case for every test, without any positivity).

## Nonclaims

No pointwise readback for arbitrary free states or zero-flux angles: both
readbacks hold only almost everywhere, from the regular-contact support of
the actual sources. No other measure, source law, or estimate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNativeFreeSpine ActualNativeKeptFreeReadback ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

private instance sFinite_actualSource_selected (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) : SFinite (actualSource data wf d epsilon) :=
  (canonicalSchedule wf).sFinite_definition73ScheduledRegularJointMeasure
    (canonicalFamily wf) epsilon

/-- Iterated integrals agree when their integrands agree almost everywhere
on the angle-first product. -/
private theorem lintegral_lintegral_congr_of_ae_prod {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} [SFinite μ] {ν : Measure Y} [SFinite ν]
    {F G : X → Y → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    (hG : Measurable (Function.uncurry G))
    (same : ∀ᵐ pair ∂ν.prod μ, F pair.2 pair.1 = G pair.2 pair.1) :
    (∫⁻ x, ∫⁻ y, F x y ∂ν ∂μ) = ∫⁻ x, ∫⁻ y, G x y ∂ν ∂μ := by
  rw [lintegral_lintegral_swap hF.aemeasurable, lintegral_lintegral_swap hG.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod same] with y inner
  exact lintegral_congr_ae inner

/-! ## Selected normal `{3}` nodes -/

section Normal

variable {source target : MoleculeData} (deletion : ODeletion source target)

/-- **Selected O readback.** For almost every state of the actual free
source, the free reader of every restored parent state is that state. -/
theorem normalSelect_ae_freeReader (d : ℕ) (epsilon : ℝ) :
    ∀ᵐ state ∂actualSource (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true)
      (generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true) d epsilon,
      ∀ (old : (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true).incidence.Edge)
        (theta : AngularVariables d),
        freeReader source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d
          (restore deletion old epsilon state theta) = state :=
  ActualSelectedAngularFreeReadback.ae_freeReader_restore deletion
    (canonicalSchedule (generalCutOutputData_wellFormed source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true))
    (canonicalFamily (generalCutOutputData_wellFormed source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)) epsilon

/-- **Selected O nodes read back the free state** inside the flux-weighted
angular integral against the actual free source. -/
theorem normalSelect_lintegral_mul_freeReader
    (old : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Edge)
    (d : ℕ) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞)
    (H : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData source
      deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true).incidence → ℝ≥0∞) :
    (∫⁻ state, ∫⁻ theta, flux deletion old state theta *
        Q (restore deletion old epsilon state theta) *
        H (freeReader source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d
          (restore deletion old epsilon state theta))
      ∂angularMeasure d
      ∂actualSource (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true)
        (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true) d epsilon) =
      ∫⁻ state, ∫⁻ theta, flux deletion old state theta *
          Q (restore deletion old epsilon state theta) * H state
        ∂angularMeasure d
        ∂actualSource (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true)
          (generalCutOutputData_wellFormed source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true) d epsilon := by
  apply lintegral_congr_ae
  filter_upwards [normalSelect_ae_freeReader deletion d epsilon] with state read
  refine lintegral_congr fun theta => ?_
  rw [read old theta]

end Normal

/-! ## Selected normal C nodes -/

section Collision

open ActualNormalCSourceReadback (freeSchedule freePresentations)
open ActualNormalCBottomAngular (chosenPresentations)

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
  (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
  (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
    Finset.univ Finset.univ)

local notation "FreeData" => generalCutOutputData source wf (Finset.univ.erase site) true
local notation "freeWF" => generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true
local notation "Geometry" => ActualMixedNormalAngularPrefix.CGeometry source site
local notation "P" => chosenPresentations source wf site full kind shape (canonicalFamily wf)

/-- Top-first geometry: the weighted-source readback, read on the unweighted
angular product with the actual free source wherever the flux is nonzero. -/
private theorem ae_top_freeReader
    (first : {schedule : source.incidence.Definition73AtomLinearization //
      (schedule.indexOf site).val = 0})
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ pair ∂(angularMeasure d).prod (actualSource FreeData freeWF d epsilon),
      ActualNormalCStepAngular.flux source wf site full kind shape
          (Sum.inl first : Geometry) pair.2 pair.1 ≠ 0 →
        freeReader source wf (Finset.univ.erase site) d
          (ActualNormalCStepAngular.restore source wf site full kind shape
            (Sum.inl first : Geometry) epsilon pair.2 pair.1) = pair.2 := by
  have read := ActualTopCWeightedReadback.ae_weightedSource_actualFreeReader source wf site
    full kind shape first.val first.property (canonicalFamily wf) hd he
  have density : Measurable (fun pair : AngularVariables d ×
      Definition73AllEdgeRealAssociatedVariables d (FreeData).incidence =>
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ActualTopCWeightedSupport.angularFlux source wf site full kind shape pair) :=
    measurable_const.mul (ActualTopCWeightedSupport.measurable_angularFlux source wf site
      full kind shape)
  have same : (freeSchedule source wf site first.val).definition73ScheduledRegularJointMeasure
        (d := d) (freePresentations source wf site P) epsilon =
      actualSource FreeData freeWF d epsilon :=
    (freeSchedule source wf site first.val).definition73ScheduledRegularJointMeasure_eq_of_choices
      (canonicalSchedule freeWF) (freeWF).linePathWellFormed _ (canonicalFamily freeWF) epsilon
  have unweighted : ∀ᵐ pair ∂((angularMeasure d).prod
        ((freeSchedule source wf site first.val).definition73ScheduledRegularJointMeasure
          (d := d) (freePresentations source wf site P) epsilon)).withDensity
        (fun pair => ENNReal.ofReal (epsilon ^ (d - 1)) *
          ActualTopCWeightedSupport.angularFlux source wf site full kind shape pair),
      ActualNormalCFreeReadback.actualFreeReader source wf site
        (ActualTopCWeightedSupport.restoration source wf site full kind shape first.val
          first.property (canonicalFamily wf) epsilon pair) = pair.2 := read
  rw [ae_withDensity_iff density, same] at unweighted
  filter_upwards [unweighted] with pair readback nonzero
  exact readback (mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos he _)).ne' nonzero)

/-- Bottom-last geometry: the weighted-source readback, read on the
unweighted angular product with the actual free source wherever the flux is
nonzero. -/
private theorem ae_bottom_freeReader
    (last : {schedule : source.incidence.Definition73AtomLinearization //
      (schedule.indexOf site).val + 1 = source.incidence.atomCount})
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ pair ∂(angularMeasure d).prod (actualSource FreeData freeWF d epsilon),
      ActualNormalCStepAngular.flux source wf site full kind shape
          (Sum.inr last : Geometry) pair.2 pair.1 ≠ 0 →
        freeReader source wf (Finset.univ.erase site) d
          (ActualNormalCStepAngular.restore source wf site full kind shape
            (Sum.inr last : Geometry) epsilon pair.2 pair.1) = pair.2 := by
  have read := ActualNormalCWeightedSupport.ae_weightedSource_actualFreeReader source wf site
    full kind shape last.val last.property (canonicalFamily wf) hd he
  have density : Measurable (fun pair : AngularVariables d ×
      Definition73AllEdgeRealAssociatedVariables d (FreeData).incidence =>
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ActualNormalCWeightedSupport.angularFlux source wf site full kind shape pair) :=
    measurable_const.mul (ActualNormalCWeightedSupport.measurable_angularFlux source wf site
      full kind shape)
  have same : (freeSchedule source wf site last.val).definition73ScheduledRegularJointMeasure
        (d := d) (freePresentations source wf site P) epsilon =
      actualSource FreeData freeWF d epsilon :=
    (freeSchedule source wf site last.val).definition73ScheduledRegularJointMeasure_eq_of_choices
      (canonicalSchedule freeWF) (freeWF).linePathWellFormed _ (canonicalFamily freeWF) epsilon
  have unweighted : ∀ᵐ pair ∂((angularMeasure d).prod
        ((freeSchedule source wf site last.val).definition73ScheduledRegularJointMeasure
          (d := d) (freePresentations source wf site P) epsilon)).withDensity
        (fun pair => ENNReal.ofReal (epsilon ^ (d - 1)) *
          ActualNormalCWeightedSupport.angularFlux source wf site full kind shape pair),
      ActualNormalCFreeReadback.actualFreeReader source wf site
        (ActualNormalCWeightedSupport.restoration source wf site full kind shape last.val
          last.property (canonicalFamily wf) epsilon pair) = pair.2 := read
  rw [ae_withDensity_iff density, same] at unweighted
  filter_upwards [unweighted] with pair readback nonzero
  exact readback (mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos he _)).ne' nonzero)

/-- **Selected C readback.** Almost everywhere on the angular product with
the actual free source, wherever the incoming flux is nonzero, the free
reader of the restored parent state is the free state, in both geometries. -/
theorem collisionSelect_ae_freeReader (geometry : Geometry)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ pair ∂(angularMeasure d).prod (actualSource FreeData freeWF d epsilon),
      ActualNormalCStepAngular.flux source wf site full kind shape geometry pair.2 pair.1 ≠ 0 →
        freeReader source wf (Finset.univ.erase site) d
          (ActualNormalCStepAngular.restore source wf site full kind shape geometry epsilon
            pair.2 pair.1) = pair.2 := by
  cases geometry with
  | inl first => exact ae_top_freeReader source wf site full kind shape first hd he
  | inr last => exact ae_bottom_freeReader source wf site full kind shape last hd he

/-- **Selected C nodes read back the free state** inside the flux-weighted
angular integral against the actual free source. -/
theorem collisionSelect_lintegral_mul_freeReader (geometry : Geometry)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q)
    {H : Definition73AllEdgeRealAssociatedVariables d (FreeData).incidence → ℝ≥0∞}
    (hH : Measurable H) :
    (∫⁻ state, ∫⁻ theta,
        ActualNormalCStepAngular.flux source wf site full kind shape geometry state theta *
          Q (ActualNormalCStepAngular.restore source wf site full kind shape geometry epsilon
            state theta) *
          H (freeReader source wf (Finset.univ.erase site) d
            (ActualNormalCStepAngular.restore source wf site full kind shape geometry epsilon
              state theta))
      ∂angularMeasure d ∂actualSource FreeData freeWF d epsilon) =
      ∫⁻ state, ∫⁻ theta,
          ActualNormalCStepAngular.flux source wf site full kind shape geometry state theta *
            Q (ActualNormalCStepAngular.restore source wf site full kind shape geometry epsilon
              state theta) * H state
        ∂angularMeasure d ∂actualSource FreeData freeWF d epsilon := by
  have hFlux := ActualNormalCStepAngular.measurable_flux source wf site full kind shape
    geometry (d := d)
  have hRestore := ActualNormalCStepAngular.measurable_restore source wf site full kind shape
    geometry (d := d) epsilon
  have hRead := (measurable_freeReader source wf (Finset.univ.erase site) d).comp hRestore
  apply lintegral_lintegral_congr_of_ae_prod
  · exact (hFlux.mul (hQ.comp hRestore)).mul (hH.comp hRead)
  · exact (hFlux.mul (hQ.comp hRestore)).mul (hH.comp measurable_fst)
  · filter_upwards [collisionSelect_ae_freeReader source wf site full kind shape geometry hd he]
      with pair read
    by_cases zero : ActualNormalCStepAngular.flux source wf site full kind shape geometry
        pair.2 pair.1 = 0
    · simp only [zero, zero_mul]
    · rw [read zero]

end Collision

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
