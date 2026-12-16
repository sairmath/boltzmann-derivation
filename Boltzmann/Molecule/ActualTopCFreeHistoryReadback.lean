module

public import Boltzmann.Molecule.ActualTopCFreeRawSource

/-!
# Exact history coordinates of the actual first-C restoration

The complete terminal chart reads the original bottom, original first
ordered output/time, and each retained atom's full output/time at its
literal shifted index. Passing through the actual free raw inverse chart
then returns the SAME free atom's ordered pair and signed clock.
These pointwise coordinate identities require no contact support, phase
alignment, bottom geometry, positivity or source equality. The actual
cut-free bottom correspondence remains a separate geometric obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCFreeHistoryReadback

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open ActualNormalCSourceReadback ActualNormalCFirstSchedule ActualTopCShiftedSuffix
open ActualNormalCFreeRawAngular ActualTopCFreeRawSource RegularJointBackwardAssembly

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S true)

/-- The complete original bottom/output chart of C2274's restoration.
The finite cast changes only the proved equal count, not an atom index. -/
theorem restore_coordinates {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) :
    definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations
        (ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier history) =
      (earlier.1, fun atom => Fin.cons (α := fun _ => Definition73LocalPhaseTimeOutput d)
        (earlier.2 0) history.2
        (Fin.cast (free_atomCount_succ source wf site schedule first).symm
          (schedule.indexOf atom))) := by
  rw [ActualTopCSourceSuffix.restore, terminalStateMeasurableEquiv_apply,
    MeasurableEquiv.apply_symm_apply,
    RawIncidence.Definition73AtomLinearization.definition73GrowingHistoryTerminalMeasurableEquiv_symm_apply]
  rfl

/-- Every original bottom phase, including each empty line, is retained
from the explicit first history; it is not replaced by the free bottom. -/
theorem restore_bottom {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) :
    definition73BottomEndPhaseRestriction
        (ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier history).1 =
      earlier.1 :=
  congrArg Prod.fst (restore_coordinates source wf site schedule first presentations earlier history)

/-- The selected original first atom reads exactly its retained first
ordered output and signed time, regardless of the supplied free history. -/
theorem restore_firstOutput {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) :
    (presentations site).kernelOutputCoordinates
        (ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier history) =
      earlier.2 0 := by
  have read := congrArg
    (fun tuple : Definition73BottomEndPhaseConfiguration d (M) ×
      ((M).Atom → Definition73LocalPhaseTimeOutput d) => tuple.2 site)
    (restore_coordinates source wf site schedule first presentations earlier history)
  have indexEq :
      Fin.cast (free_atomCount_succ source wf site schedule first).symm
        (schedule.indexOf site) = (0 : Fin ((Free).atomCount + 1)) := Fin.ext first
  dsimp only at read
  rw [indexEq, Fin.cons_zero] at read
  exact read

/-- Each actual retained atom reads at its SAME free index shifted by one,
including both ordered phases and the literal original signed clock. -/
theorem restore_retainedOutput {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount)
    (atom : (Free).Atom) :
    (presentations (generalCutOutputAtomEquiv source wf S true atom).val).kernelOutputCoordinates
        (ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier history) =
      history.2 ((freeSchedule source wf site schedule).indexOf atom) := by
  let original := (generalCutOutputAtomEquiv source wf S true atom).val
  let position := (freeSchedule source wf site schedule).indexOf atom
  have shifted : (schedule.indexOf original).val = position.val + 1 := by
    have actual := ActualNormalCFirstSchedule.freeSchedule_originalIndex
      source wf site schedule first position
    simpa only [position, RawIncidence.Definition73AtomLinearization.atomAt_indexOf]
      using actual
  have indexEq :
      Fin.cast (free_atomCount_succ source wf site schedule first).symm
        (schedule.indexOf original) = position.succ := Fin.ext shifted
  have read := congrArg
    (fun tuple : Definition73BottomEndPhaseConfiguration d (M) ×
      ((M).Atom → Definition73LocalPhaseTimeOutput d) => tuple.2 original)
    (restore_coordinates source wf site schedule first presentations earlier history)
  dsimp only at read
  rw [indexEq, Fin.cons_succ] at read
  exact read

/-- The inverse actual free terminal chart reads its own full ordered
output/time, with the actual free atom identity unchanged. -/
theorem freeHistoryOfRaw_output {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) (atom : (Free).Atom) :
    (freeHistoryOfRaw source wf site schedule presentations raw).2
        ((freeSchedule source wf site schedule).indexOf atom) =
      (freePresentations source wf site presentations atom).kernelOutputCoordinates raw := by
  change (definition73AtomOutputHistoryMeasurableEquiv freePath
      (freePresentations source wf site presentations) raw).2
        ((freeSchedule source wf site schedule).atomAt
          ((freeSchedule source wf site schedule).indexOf atom)) = _
  rw [RawIncidence.Definition73AtomLinearization.atomAt_indexOf]
  rfl

/-- Complete original bottom retention for C2276's actual free RAW decoder. -/
theorem restoreRaw_bottom {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) :
    definition73BottomEndPhaseRestriction
        (restoreRaw source wf site schedule first presentations earlier raw).1 = earlier.1 :=
  restore_bottom source wf site schedule first presentations earlier
    (freeHistoryOfRaw source wf site schedule presentations raw)

/-- Original first pair/time retention for the SAME actual free RAW decoder. -/
theorem restoreRaw_firstOutput {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) :
    (presentations site).kernelOutputCoordinates
        (restoreRaw source wf site schedule first presentations earlier raw) = earlier.2 0 :=
  restore_firstOutput source wf site schedule first presentations earlier
    (freeHistoryOfRaw source wf site schedule presentations raw)

/-- All retained outputs and clocks of the restored original raw state
are the supplied actual free raw coordinates, not a source-law premise. -/
theorem restoreRaw_retainedOutput {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) (atom : (Free).Atom) :
    (presentations (generalCutOutputAtomEquiv source wf S true atom).val).kernelOutputCoordinates
        (restoreRaw source wf site schedule first presentations earlier raw) =
      (freePresentations source wf site presentations atom).kernelOutputCoordinates raw :=
  (restore_retainedOutput source wf site schedule first presentations earlier
    (freeHistoryOfRaw source wf site schedule presentations raw) atom).trans
      (freeHistoryOfRaw_output source wf site schedule presentations raw atom)

end

end Boltzmann.Molecule.ActualTopCFreeHistoryReadback
