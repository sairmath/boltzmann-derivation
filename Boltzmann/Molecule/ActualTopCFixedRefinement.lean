module

public import Boltzmann.Molecule.ActualTopCNativeSource
public import Boltzmann.Molecule.ActualTerminalNativeRecoveredSource

/-!
# One genuine native refinement of the actual top-C fixed child

The original co-singleton cut has an actual singleton C fixed child B.
Its own canonical schedule, SAME transported chosen presentation, all-C
property, terminal index and top-fixed boundary are derived internally.
The selected singleton is proved to be ALL of B's atoms. The independently
constructed terminalNativeCutKernel on B is applied at the SAME literal
copiedTop of the original free state, with the complete joint continuation.

This is one total-selection native refinement of B, not an arbitrary fixed
tree or a bottom-oriented result. Neither fullness of B nor a conditional
source equation is assumed. Empty coordinates, signed clocks and possibly
infinite nonnegative integrals are retained without mass normalization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCFixedRefinement

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery RetainedFixedTopDisintegration
open ActualNormalCSourceReadback ActualNormalCBottomAngular
open ActualNormalCNativeState ActualNormalThreeAngularChart
open ActualTopCFixedState ActualTopCCopiedAnchor
open TerminalNativeCutKernel ActualTerminalNativeRecoveredSource
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "B" => generalCutOutputData source wf S false
local notation "Fixed" => MoleculeData.incidence B
local notation "fixedWF" => generalCutOutputData_wellFormed source wf S false
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed fixedWF
local notation "scheduleB" => nativeSchedule source wf site

/-- The literal zero index in the actual singleton fixed child's OWN schedule. -/
def refinementLast (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) :
    Fin (Fixed).atomCount :=
  ⟨0, by rw [fixed_one source wf site shape]; decide⟩

theorem refinementLast_terminal
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) :
    (refinementLast source wf site shape).val + 1 = (Fixed).atomCount := by
  change 0 + 1 = (Fixed).atomCount
  exact (fixed_one source wf site shape).symm

/-- This is a genuine whole-set refinement of B, not a proper singleton cut. -/
theorem refinementSelection_eq_univ
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) :
    ({(scheduleB).atomAt (refinementLast source wf site shape)} : Finset (Fixed).Atom) =
      Finset.univ := by
  ext atom
  constructor
  · intro _
    exact Finset.mem_univ atom
  · intro _
    exact Finset.mem_singleton.mpr
      (fixed_onlyAtom source wf site shape
        ((scheduleB).atomAt (refinementLast source wf site shape)) atom)

/-- All fixed ends of the ACTUAL child are top ends, from the original
first-site schedule and the SAME transported first-fixed presentation. -/
theorem fixed_end_isTop
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (edge : (Fixed).Edge) (member : edge ∈ (Fixed).fixedEndEdges) :
    (Fixed).IsTopEnd edge := by
  let atom := nativeAtom source wf site shape
  exact (ActualTopCNativeGeometry.topShape source wf site full kind shape
    presentations atom edge).mpr (Or.inl
      ((ActualTopCNativeGeometry.fixedShape source wf site full kind shape
        schedule first presentations atom edge).mp member))



/-- At EVERY supplied fixed tuple, the actual singleton child's retained
source equals its independently defined own-output native composition. -/
theorem lintegral_fixed_eq_native_refinement
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (fixed : FixedTopPhase d (Fixed))
    {Q : Definition73AllEdgeRealAssociatedVariables d (Fixed) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ next, Q next ∂retainedFixedTopKernel scheduleB fixedPath (nativePresentations source wf site full kind shape presentations) epsilon fixed) =
      ∫⁻ pair, Q (recoverOriginalCutPair B fixedWF ({(nativeSchedule source wf site).atomAt (refinementLast source wf site shape)} : Finset (Fixed).Atom) d pair)
        ∂terminalNativeCutKernel B fixedWF scheduleB (refinementLast source wf site shape) (refinementLast_terminal source wf site shape) (fixed_end_isTop source wf site full kind shape schedule first presentations)
          (nativePresentations source wf site full kind shape presentations) epsilon fixed := by
  exact lintegral_recovered_terminalNativeCut B fixedWF scheduleB (refinementLast source wf site shape)
    (refinementLast_terminal source wf site shape) (fixed_end_isTop source wf site full kind shape schedule first presentations) (nativePresentations source wf site full kind shape presentations) (fixed_kind source wf site kind) epsilon fixed hQ

/-- The SAME arbitrary complete joint continuation of the actual free
state and recovered fixed state, under the SAME actual outer free source.
The fixed argument is literally copiedTop of that state, not an AE substitute. -/
theorem lintegral_free_retained_eq_native_refinement
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ)
    {F : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73AllEdgeRealAssociatedVariables d (Fixed) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ state, ∫⁻ next, F (state, next)
      ∂retainedFixedTopKernel scheduleB fixedPath (nativePresentations source wf site full kind shape presentations) epsilon
        (copiedTop source wf site full state)
      ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
        (freePresentations source wf site
          (chosenPresentations source wf site full kind shape presentations)) epsilon) =
      ∫⁻ state, ∫⁻ pair, F (state, recoverOriginalCutPair B fixedWF ({(nativeSchedule source wf site).atomAt (refinementLast source wf site shape)} : Finset (Fixed).Atom) d pair)
        ∂terminalNativeCutKernel B fixedWF scheduleB (refinementLast source wf site shape) (refinementLast_terminal source wf site shape) (fixed_end_isTop source wf site full kind shape schedule first presentations)
          (nativePresentations source wf site full kind shape presentations) epsilon (copiedTop source wf site full state)
        ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
          (freePresentations source wf site
            (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  apply lintegral_congr
  intro state
  exact lintegral_fixed_eq_native_refinement source wf site full kind shape
    schedule first presentations epsilon (copiedTop source wf site full state)
    (hF.comp (measurable_const.prodMk measurable_id))

/-- Actual original full source through a non-leaf native refinement of
its top-oriented C fixed child. Both recoveries preserve the complete Q;
the outer free law, copied boundary, presentations and epsilon are unchanged. -/
theorem lintegral_original_eq_free_native_refinement
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ}
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ original, Q original
      ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
      ∫⁻ state, ∫⁻ pair,
        Q (recoverOriginalCutPair source wf S d
          (state, recoverOriginalCutPair B fixedWF ({(nativeSchedule source wf site).atomAt (refinementLast source wf site shape)} : Finset (Fixed).Atom) d pair))
        ∂terminalNativeCutKernel B fixedWF scheduleB (refinementLast source wf site shape) (refinementLast_terminal source wf site shape) (fixed_end_isTop source wf site full kind shape schedule first presentations)
          (nativePresentations source wf site full kind shape presentations) epsilon (copiedTop source wf site full state)
        ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
          (freePresentations source wf site
            (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  refine (ActualTopCNativeSource.lintegral_original_eq_free_retained
    source wf site full kind shape schedule first presentations
    originalSchedule originalPresentations hd he hQ).trans ?_
  exact lintegral_free_retained_eq_native_refinement source wf site full kind shape
    schedule first presentations epsilon
    (hQ.comp (measurable_recoverOriginalCutPair source wf S d))

end

end Boltzmann.Molecule.ActualTopCFixedRefinement
