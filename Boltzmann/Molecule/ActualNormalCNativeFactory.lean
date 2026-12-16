module

public import Boltzmann.Molecule.ActualTopCNativeSource
public import Boltzmann.Molecule.ActualNormalCNativeSource
public import Boltzmann.Molecule.ActualNormalCSchedule

/-!
# Geometry-first actual normal-C native source factory

The actual unique fixed port chooses top or bottom, and the existing
extreme-schedule producer chooses a legal ORIGINAL schedule before any
dimension, radius, physical state or test. The transported chosen family
is the SAME family in both branches: the auxiliary family in the finite
carrier existence theorem is not substituted for it.

Each branch factors the complete original test through the independently
defined native retained kernel at the actual copied fixed tuple, integrated
against the actual free source. This is the co-singleton normal-C insertion
producer for a finite mixed consumer, not finite mixed closure itself.
No ODeletion, reader/source/anchor equation, mass one, all-C assumption,
new kernel representation or new compatibility record is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCNativeFactory

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery RetainedFixedBottomDisintegration
open RetainedFixedTopDisintegration
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCNativeState
open ActualTopCCopiedAnchor
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S false)

/-- Actual normal-C insertion with geometry chosen before all analytic
inputs. The disjunction records the genuine side, its legal extreme
original schedule, the fixed-first port of the SAME transported family,
and the complete native source factorization for every measurable Q.
The copiedTop and copiedBottom inputs are literal restrictions of the
same existing Definition 8.12 copiedParameters, not boundary choices. -/
theorem exists_extreme_native_source
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    ∃ (port : (Fixed).Port) (schedule : (M).Definition73AtomLinearization),
      (Fixed).edgeForm ((Fixed).portEdge port) = .nonemptyEnd .fixed ∧
      (∀ other : (Fixed).Port,
        (Fixed).edgeForm ((Fixed).portEdge other) = .nonemptyEnd .fixed ↔ other = port) ∧
      (((Fixed).portSide port = .top ∧
        (schedule.indexOf site).val = 0 ∧
        (∀ atom : (Fixed).Atom,
          (nativePresentations source wf site full kind shape presentations atom).topPortAtSlot 0 = port) ∧
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∀ (originalSchedule : (M).Definition73AtomLinearization)
            (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
            (Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞),
          Measurable Q →
          (∫⁻ original, Q original
            ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
            ∫⁻ state, ∫⁻ next, Q (recoverOriginalCutPair source wf S d (state, next))
              ∂retainedFixedTopKernel (ActualTopCFixedState.nativeSchedule source wf site)
                fixedPath (nativePresentations source wf site full kind shape presentations)
                epsilon (copiedTop source wf site full state)
              ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
                (freePresentations source wf site
                  (chosenPresentations source wf site full kind shape presentations)) epsilon) ∨
       ((Fixed).portSide port = .bottom ∧
        (schedule.indexOf site).val + 1 = (M).atomCount ∧
        (∀ atom : (Fixed).Atom,
          (nativePresentations source wf site full kind shape presentations atom).bottomPortAtSlot 0 = port) ∧
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∀ (originalSchedule : (M).Definition73AtomLinearization)
            (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
            (Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞),
          Measurable Q →
          (∫⁻ original, Q original
            ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
            ∫⁻ state, ∫⁻ next, Q (recoverOriginalCutPair source wf S d (state, next))
              ∂retainedFixedBottomKernel (ActualNormalCNativeSource.nativeSchedule source wf site)
                (nativePresentations source wf site full kind shape presentations)
                epsilon (copiedBottom source wf site full state)
              ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
                (freePresentations source wf site
                  (chosenPresentations source wf site full kind shape presentations)) epsilon)) := by
  obtain ⟨_, port, _, _, _, _, _, _, fixedForm, uniqueFixed, _, _, _, _⟩ :=
    ActualNormalCCarriers.exists_fixed_family_and_carriers source wf full site kind shape
  obtain ⟨schedule, extreme⟩ :=
    ActualNormalCSchedule.exists_extreme_schedule source wf full site kind shape
  refine ⟨port, schedule, fixedForm, uniqueFixed, ?_⟩
  cases side : (Fixed).portSide port with
  | top =>
      have first : (schedule.indexOf site).val = 0 := (extreme port fixedForm).2 side
      refine Or.inl ⟨rfl, first, ?_, ?_⟩
      · intro atom
        apply (uniqueFixed _).mp
        apply ((Fixed).mem_fixedEndEdges _).mp
        exact (ActualTopCNativeGeometry.fixedShape source wf site full kind shape
          schedule first presentations atom _).mpr rfl
      · intro d hd epsilon he originalSchedule originalPresentations Q hQ
        exact ActualTopCNativeSource.lintegral_original_eq_free_retained
          source wf site full kind shape schedule first presentations
          originalSchedule originalPresentations hd he hQ
  | bottom =>
      have last : (schedule.indexOf site).val + 1 = (M).atomCount :=
        (extreme port fixedForm).1 side
      refine Or.inr ⟨rfl, last, ?_, ?_⟩
      · intro atom
        apply (uniqueFixed _).mp
        apply ((Fixed).mem_fixedEndEdges _).mp
        exact (ActualNormalCNativeState.fixedShape source wf site full kind shape
          schedule last presentations atom _).mpr rfl
      · intro d hd epsilon he originalSchedule originalPresentations Q hQ
        exact ActualNormalCNativeSource.lintegral_original_eq_free_retained
          source wf site full kind shape schedule last presentations
          originalSchedule originalPresentations hd he hQ

end

end Boltzmann.Molecule.ActualNormalCNativeFactory
