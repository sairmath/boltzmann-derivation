module

public import Boltzmann.Molecule.Definition814TerminalFixedHistoryChart
public import Boltzmann.Molecule.Definition814TerminalFixedHistoryInverse
public import Boltzmann.Molecule.Definition73TerminalFixedTopRawSurface

/-!
# Exact actual fixed raw output after original-history reconstruction

Appending an arbitrary local ordered output and signed clock, then applying
the EXISTING original terminal raw chart, preserves the whole preceding
history under its literal original strict-prefix projection.

If that preceding history was constructed by extending an independently
supplied complete actual fixed-output history, the ACTUAL fixed raw cut
output is exactly its existing terminal state chart on that SAME history.
The original supplied top may be arbitrary; it restores omitted original
spectators but does not change the actual fixed output. The final local
output is arbitrary as well.

These are pointwise identities, including empty fixed prefixes. No contact,
support, fixed-ends-are-top, fullness, positivity, source identity or measure
premise is used, and no cut-source measure identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFixedRawReconstruction

open Classical
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open TerminalFixedTopRawSurface RegularJointBackwardAssembly
open TerminalCutSchedule TerminalFixedLineEmbedding
open TerminalFixedHistoryChart TerminalFixedBackwardKernel
open TerminalFixedSourceReconstruction TerminalFixedHistoryInverse

noncomputable section

/-- Decoding the entire appended history into the original raw state and
then taking its original strict prefix recovers that SAME preceding history. -/
theorem terminalRawChart_append_prefix
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (last : index.val + 1 = M.atomCount)
    (past : Definition73GrowingHistoryPrefix d M index.val)
    (output : Definition73LocalPhaseTimeOutput d) :
    schedule.definition73GrowingHistoryPrefixProjection (Nat.le_of_lt index.isLt)
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations
        (terminalRawChart schedule hpath presentations index last
          (definition73GrowingHistoryAppend index.val (past, output)))) = past := by
  rw [terminalRawChart_coordinates]
  apply Prod.ext
  · rfl
  · funext earlier
    let original : Fin M.atomCount :=
      ⟨earlier.val, Nat.lt_of_lt_of_le earlier.isLt (Nat.le_of_lt index.isLt)⟩
    have sameIndex : Fin.cast last.symm (schedule.indexOf (schedule.atomAt original)) =
        earlier.castSucc := by
      apply Fin.ext
      change (schedule.indexOf (schedule.atomAt original)).val = original.val
      exact congrArg Fin.val (schedule.indexOf_atomAt original)
    change Fin.snoc (α := fun _ => Definition73LocalPhaseTimeOutput d)
      past.2 output (Fin.cast last.symm (schedule.indexOf (schedule.atomAt original))) =
        past.2 earlier
    rw [sameIndex]
    exact Fin.snoc_castSucc (α := fun _ => Definition73LocalPhaseTimeOutput d)
      output past.2 earlier

variable {d : ℕ}
variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed selection false)
local notation "fixedSchedule" => terminalOutputSchedule data wellFormed schedule last false

/-- The actual fixed raw cut output of the reconstructed original state
is exactly the existing fixed terminal chart on the independently supplied
SAME complete fixed history. No event, signed clock or bottom is replaced. -/
theorem terminalFixed_output_reconstructed_history
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (fixedHistory : Definition73GrowingHistoryPrefix d (Fixed) (Fixed).atomCount)
    (output : Definition73LocalPhaseTimeOutput d) :
    generalCutOutputState data wellFormed selection false
      (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
        (terminalRawChart schedule wellFormed.linePathWellFormed presentations last hlast
          (definition73GrowingHistoryAppend last.val
            (terminalFixedHistoryExtend data wellFormed schedule last hlast allC top fixedHistory,
              output)))) =
      terminalStateMeasurableEquiv fixedSchedule fixedPath
        (terminalFixedPresentations data wellFormed schedule last presentations) fixedHistory := by
  rw [terminalFixed_output_eq_terminalState data wellFormed schedule last hlast allC presentations,
    terminalRawChart_append_prefix,
    terminalFixedHistoryRestrict_extend]

end

end Boltzmann.Molecule.TerminalFixedRawReconstruction
