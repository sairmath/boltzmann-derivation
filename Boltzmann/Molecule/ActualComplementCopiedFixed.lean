module

public import Boltzmann.Molecule.ActualMixedTwoAnchorReadback

/-!
# Actual complement copied parameters after original-clock restoration

The free output of the actual co-singleton cut does not read the removed
atom's clock. Its complete state and the fixed phase reader therefore survive
arbitrary restoration of that original signed clock. On ONE own-free-source
contact event, the arbitrary-Extra readback supplies the actual copied-fixed
tuple for every extra phase and every restored time simultaneously.
This is the fixed-boundary input for the normal-three native child pairing;
no native kernel, remaining-word identity, or mass normalization is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComplementCopiedFixed

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutOutputKernelComposition
open ActualDeletedComplementSource ActualODeletionZeroExpansion
open ReviewerP814MixedTwoNativeInsertion ReviewerP814MixedTwoFreeReadback
open ReviewerP814MixedTwoAnchorReadback

noncomputable section
attribute [local instance] Classical.propDecidable

variable {source target : MoleculeData} {d : ℕ} (deletion : ODeletion source target)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S true)
local notation "B" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S false)
local notation "Extra" => {edge : target.incidence.Edge //
  (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
    target.incidence.edgeForm edge = EdgeForm.emptyEnd}

/-- Restoring the actual deleted clock changes neither the entire free reader
nor any actual fixed phase. Retention is derived from the true output atom
decoder, not supplied as an alignment or source-support premise. -/
theorem free_reader_and_fixed_phase_update_deleted_clock
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) (time : ℝ) :
    let updated := (state.1, Function.update state.2 deletion.site.atom time)
    generalCutOutputState source deletion.sourceWellFormed S true
        (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S updated) =
      generalCutOutputState source deletion.sourceWellFormed S true
        (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S state) ∧
    definition73RestrictFixedPhase d B
        (generalCutOutputState source deletion.sourceWellFormed S false
          (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
            deletion.sourceWellFormed.parentAcyclic S updated)).1 =
      definition73RestrictFixedPhase d B
        (generalCutOutputState source deletion.sourceWellFormed S false
          (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
            deletion.sourceWellFormed.parentAcyclic S state)).1 := by
  intro updated
  constructor
  · apply Prod.ext
    · rfl
    · funext atom
      let original := generalCutOutputAtomEquiv source deletion.sourceWellFormed S true atom
      have retained : original.val ≠ deletion.site.atom :=
        (Finset.mem_erase.mp (of_decide_eq_true original.property)).1
      change Function.update state.2 deletion.site.atom time original.val = state.2 original.val
      exact Function.update_of_ne retained time state.2
  · rfl

/-- The complete actual copied-fixed tuple agrees with the restored fixed
reader on ONE own-free-source event, simultaneously for every genuine Extra
tuple and every original deleted clock. Fullness is used only by the existing
actual anchor producer to eliminate inherited original fixed coordinates. -/
theorem ae_copied_fixed_tuple_all_extra_restored_clock
    (full : source.IsFull) (scheduleA : (A).Definition73AtomLinearization)
    (pA : (A).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂scheduleA.definition73ScheduledRegularJointMeasure (d := d) pA epsilon,
      ∀ (extra : Extra → PhasePoint d) (time : ℝ),
      let expanded := zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, extra))
      let restored := (expanded.1, Function.update expanded.2 deletion.site.atom time)
      generalCutOutputState source deletion.sourceWellFormed S true
          (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
            deletion.sourceWellFormed.parentAcyclic S restored) = state ∧
      generalCutOutputFixedParameters source deletion.sourceWellFormed S d false
          (generalCutAnchoredParameters source deletion.sourceWellFormed S d
            (full_original_fixed source full d)
            (definition73RestrictStarPhase d A state.1, state.2)) =
        definition73RestrictFixedPhase d B
          (generalCutOutputState source deletion.sourceWellFormed S false
            (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
              deletion.sourceWellFormed.parentAcyclic S restored)).1 := by
  filter_upwards [ae_free_readback_all_extra deletion scheduleA pA epsilon] with state allExtra
  intro extra time expanded restored
  have freeRead := allExtra extra
  change generalCutOutputState source deletion.sourceWellFormed S true
    (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic S expanded) = state at freeRead
  have unchanged := free_reader_and_fixed_phase_update_deleted_clock deletion expanded time
  have restoredRead : generalCutOutputState source deletion.sourceWellFormed S true
      (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic S restored) = state :=
    unchanged.1.trans freeRead
  refine ⟨restoredRead, ?_⟩
  exact anchored_fixed_tuple_eq_actual_reader_of_free_readback source
    deletion.sourceWellFormed full S restored state restoredRead.symm

end

end Boltzmann.Molecule.ActualComplementCopiedFixed
