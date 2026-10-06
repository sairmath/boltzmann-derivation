module

public import Boltzmann.Molecule.ActualTopCSourceSuffix
public import Boltzmann.Molecule.ActualNormalCPhaseSplit

/-!
# The actual top-C free bottom is constant on its own backward fiber

The genuine count-one backward kernel reads back its supplied live tuple
at EVERY input. Therefore the independently constructed free-prefix bottom
depends only on that outer live tuple, almost everywhere under THIS kernel.
The complete original test and first history remain inside the integral.

The resulting source pairing is then transported by the existing scalar-one
actual line/phase split and the actual free bottom/line volume equivalence.
It exposes one native missing phase and literal free-bottom volume, with
the genuine backward-first and free-prefix kernels still unnormalized.
No ambient AE restriction, compatibility premise, future mass-one law or
assumed source identity is used. This is preparation for the top-C angular
consumer of (9.65)--(9.66), not its final native/raw-source assembly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCFreeBottomFiber

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback ActualNormalCFirstSchedule ActualTopCShiftedSuffix
open ActualNormalCPhaseSplit BackwardPrefixJoint BackwardPrefixReadback LiveLineRestriction
open scoped ENNReal ProbabilityTheory

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S true)

/-- The free bottom determined by the complete supplied original split-live
tuple, using the same actual line embedding and the literal bottom labels. -/
def freeBottomOfLive
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (live : Definition73LinePhaseConfiguration d (M)) :
    Definition73BottomEndPhaseConfiguration d (Free) :=
  (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).symm
    (lineRestrict (freeLineEmbedding source wf site full kind shape) live)

theorem measurable_freeBottomOfLive
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ} :
    Measurable (freeBottomOfLive source wf site full kind shape (d := d)) :=
  (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).symm.measurable.comp
    (measurable_lineRestrict (freeLineEmbedding source wf site full kind shape))

/-- The required bottom equality is proved under EACH actual backward
fiber, including zero/infinite fibers, rather than restricted from volume. -/
theorem ae_freeInitialBottom_eq_outer
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (live : Definition73LinePhaseConfiguration d (M)) :
    ∀ᵐ earlier ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
      (by have bounded := (schedule.indexOf site).isLt; omega) live,
      freeInitialBottom source wf site full kind shape schedule presentations earlier =
        freeBottomOfLive source wf site full kind shape live := by
  filter_upwards [backwardPrefixKernel_ae_live_readback
    schedule wf.linePathWellFormed presentations epsilon 1
      (by have bounded := (schedule.indexOf site).isLt; omega) live] with earlier readback
  have actual : postFirstLive source wf site schedule presentations earlier = live := readback
  unfold freeInitialBottom freeBottomOfLive
  rw [actual]

/-- At the actual scalar-one assembly the derived free input is precisely
the caller's free bottom, independent of the native missing phase. -/
theorem freeBottomOfLive_assembleBottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d (Free)) (phase : PhasePoint d) :
    freeBottomOfLive source wf site full kind shape
      (assembleLive source wf site full kind shape
        (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d bottom) phase) =
      bottom := by
  unfold freeBottomOfLive
  rw [lineRestrict_assembleLive, MeasurableEquiv.symm_apply_apply]

/-- The SAME full original source, with the free-prefix input determined
only by the outer live variable. The entire earlier history stays in Q. -/
theorem lintegral_original_eq_outerLive_freePrefix
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ live : Definition73LinePhaseConfiguration d (M),
        ∫⁻ earlier, ∫⁻ history,
          Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations
            earlier history)
          ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
            freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
            (freeBottomOfLive source wf site full kind shape live)
          ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
            (by have := (schedule.indexOf site).isLt; omega) live
          ∂volume := by
  rw [ActualTopCSourceSuffix.lintegral_original_eq_backward_freePrefix
    source wf site full kind shape schedule first presentations hd he hQ]
  apply lintegral_congr
  intro live
  apply lintegral_congr_ae
  filter_upwards [ae_freeInitialBottom_eq_outer source wf site full kind shape
    schedule presentations epsilon live] with earlier same
  rw [same]

private theorem measurable_restore
    {d : ℕ} (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    Measurable (fun pair : Definition73GrowingHistoryPrefix d (M) 1 ×
      Definition73GrowingHistoryPrefix d (Free) (Free).atomCount =>
        ActualTopCSourceSuffix.restore source wf site schedule first presentations pair.1 pair.2) :=
  (RegularJointBackwardAssembly.terminalStateMeasurableEquiv
    schedule wf.linePathWellFormed presentations).measurable.comp
      ((measurable_definition73GrowingHistoryTruncation _).comp
        (measurable_prependHistory source wf site (Free).atomCount))

private theorem measurable_liveIntegral
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun live : Definition73LinePhaseConfiguration d (M) =>
      ∫⁻ earlier, ∫⁻ history,
        Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier history)
        ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
          freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
          (freeBottomOfLive source wf site full kind shape live)
        ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
          (by have := (schedule.indexOf site).isLt; omega) live) := by
  let First := Definition73GrowingHistoryPrefix d (M) 1
  let Last := Definition73GrowingHistoryPrefix d (Free) (Free).atomCount
  let Lines := Definition73LinePhaseConfiguration d (M)
  let freePrefix := (freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
    (d := d) freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
  let backward := backwardPrefixKernel (d := d)
    schedule wf.linePathWellFormed presentations epsilon 1
      (by have bounded := (schedule.indexOf site).isLt; omega)
  letI : IsSFiniteKernel freePrefix :=
    (freeSchedule source wf site schedule).isSFiniteKernel_definition73GrowingHistoryPrefixKernel
      freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
  letI : IsSFiniteKernel backward := isSFiniteKernel_backwardPrefixKernel
    schedule wf.linePathWellFormed presentations epsilon 1
      (by have bounded := (schedule.indexOf site).isLt; omega)
  let future : Kernel (Lines × First) Last := freePrefix.comap
    (fun pair => freeBottomOfLive source wf site full kind shape pair.1)
    ((measurable_freeBottomOfLive source wf site full kind shape).comp measurable_fst)
  letI : IsSFiniteKernel future := by dsimp only [future]; infer_instance
  have htest : Measurable (fun pair : (Lines × First) × Last =>
      Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations
        pair.1.2 pair.2)) :=
    hQ.comp ((measurable_restore source wf site schedule first presentations).comp
      (measurable_fst.snd.prodMk measurable_snd))
  have inner : Measurable (fun pair : Lines × First =>
      ∫⁻ history, Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations
        pair.2 history) ∂future pair) :=
    htest.lintegral_kernel_prod_right' (κ := future)
  simpa only [future, freePrefix, backward, Kernel.comap_apply] using
    (inner.lintegral_kernel_prod_right' (κ := backward))

/-- Concrete native missing-phase/free-bottom source consumer. Both exact
volume changes have scalar one; backward and future contact masses are
untouched, and Q still sees the entire reconstructed original state. -/
theorem lintegral_original_eq_phase_freeBottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ phase : PhasePoint d, ∫⁻ bottom : Definition73BottomEndPhaseConfiguration d (Free),
        ∫⁻ earlier, ∫⁻ history,
          Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations
            earlier history)
          ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
            freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl bottom
          ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
            (by have := (schedule.indexOf site).isLt; omega)
            (assembleLive source wf site full kind shape
              (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d bottom) phase)
          ∂volume ∂volume := by
  let F : Definition73LinePhaseConfiguration d (M) → ℝ≥0∞ := fun live =>
    ∫⁻ earlier, ∫⁻ history,
      Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier history)
      ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
        freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
        (freeBottomOfLive source wf site full kind shape live)
      ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
        (by have bounded := (schedule.indexOf site).isLt; omega) live
  have hF : Measurable F :=
    measurable_liveIntegral source wf site full kind shape schedule first presentations epsilon hQ
  calc
    _ = ∫⁻ live, F live ∂volume :=
      lintegral_original_eq_outerLive_freePrefix
        source wf site full kind shape schedule first presentations hd he hQ
    _ = ∫⁻ phase : PhasePoint d, ∫⁻ free : Definition73LinePhaseConfiguration d (Free),
        F (assembleLive source wf site full kind shape free phase) :=
      lintegral_originalLines_eq_phase_free source wf site full kind shape hF
    _ = _ := by
      apply lintegral_congr
      intro phase
      have htest : Measurable (fun free : Definition73LinePhaseConfiguration d (Free) =>
          F (assembleLive source wf site full kind shape free phase)) :=
        hF.comp ((measurable_assembleLive source wf site full kind shape).comp
          (measurable_id.prodMk measurable_const))
      calc
        _ = ∫⁻ bottom : Definition73BottomEndPhaseConfiguration d (Free),
            F (assembleLive source wf site full kind shape
              (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d bottom) phase) :=
          ((measurePreserving_definition73BottomEndToLinePhaseMeasurableEquiv
            (freePath).lineEnds d).lintegral_comp htest).symm
        _ = _ := by
          apply lintegral_congr
          intro bottom
          dsimp only [F]
          rw [freeBottomOfLive_assembleBottom]

end

end Boltzmann.Molecule.ActualTopCFreeBottomFiber
