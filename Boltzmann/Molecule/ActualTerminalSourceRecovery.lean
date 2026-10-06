module

public import Boltzmann.Molecule.ActualTerminalConsumedMask
public import Boltzmann.Molecule.ActualMaskHistoryPacking
public import Boltzmann.Molecule.Definition73TerminalOriginalPhaseReadback

/-!
# Actual whole-tree source recovery in the original causal schedule

The already proved tree mask removes precisely its consumed original O
branches. Its own original chain source supplies their zero residuals.
The existing mask-parametric decoder therefore recovers the ENTIRE original
history after compression, simultaneously for every original fixed tuple
and every signed clock tuple. No compatibility or source-support premise is
accepted, and no ambient AE statement is restricted to a contact measure.

This is the actual reader identity needed before transferring the original
common-profile limit to the completed tree source. It is not a volume law,
profile limit, physical acceptance claim or full P8.18 endpoint by itself.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalSourceRecovery

open Classical MeasureTheory
open ActualProfileCutTree ActualTerminalConsumedMask ActualTerminalClassStarSource
open ActualTreeConsumedMasks ActualMaskPrefixCoordinates MaskedOverlapLocalDisintegration
open TerminalOriginalPhaseReadback ActualMaskedBranchRemainder
open RawIncidence.OvSegment.OriginalChainBranchResidual

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
  (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

/-- The existing actual tree mask at the SAME original scheduled atom. -/
def treeBranchesAtIndex (index : Fin data.incidence.atomCount) : Finset Bool :=
  Finset.univ.filter fun branch =>
    (schedule.atomAt index, branch) ∈ treeConsumedMask tree presentations

theorem mem_treeBranchesAtIndex (index : Fin data.incidence.atomCount) (branch : Bool) :
    branch ∈ treeBranchesAtIndex tree schedule presentations index ↔
      (schedule.atomAt index, branch) ∈ treeConsumedMask tree presentations := by
  simp only [treeBranchesAtIndex, Finset.mem_filter, Finset.mem_univ, true_and]

theorem atomKind_overlap_of_mem (index : Fin data.incidence.atomCount) (branch : Bool)
    (member : branch ∈ treeBranchesAtIndex tree schedule presentations index) :
    data.incidence.atomKind (schedule.atomAt index) = .O :=
  treeConsumedMask_kind tree presentations _
    ((mem_treeBranchesAtIndex tree schedule presentations index branch).mp member)

theorem treeBranchesAtIndex_eq_empty_of_collision (index : Fin data.incidence.atomCount)
    (collision : data.incidence.atomKind (schedule.atomAt index) = .C) :
    treeBranchesAtIndex tree schedule presentations index = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro branch member
  have overlap := atomKind_overlap_of_mem tree schedule presentations index branch member
  rw [collision] at overlap
  cases overlap

private theorem ordered_branch_eq_of_zero {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (coordinate : data.incidence.Atom × Bool)
    (overlap : data.incidence.atomKind coordinate.1 = .O)
    (zero : branchPrintedResidual presentations 0 state coordinate = 0) :
    pairCoordinates d ((presentations coordinate.1).outgoingPhasePair state.1) coordinate.2 =
      pairCoordinates d ((presentations coordinate.1).incomingPhasePair state.1) coordinate.2 := by
  rw [branchPrintedResidual_of_overlap presentations 0 state coordinate overlap] at zero
  have equal := sub_eq_zero.mp zero
  rcases coordinate with ⟨atom, branch⟩
  cases branch <;> exact equal

/-- Actual source equations discharge the existing causal decoder's
right-inverse condition before ALL fixed phases and signed clocks. -/
theorem ae_decode_compress_original_history (d : ℕ) :
    ∀ᵐ block ∂blockMeasure tree d,
      ∀ fixed : Definition73FixedPhaseConfiguration d data.incidence,
      ∀ times : data.incidence.Atom → ℝ,
        let history := schedule.definition73GrowingHistoryTerminalMeasurableEquiv
          (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations
            (allEdgeReader tree d fixed block, times))
        decodeCompressedPrefix schedule wf.linePathWellFormed presentations
          (treeBranchesAtIndex tree schedule presentations)
          data.incidence.atomCount (Nat.le_refl data.incidence.atomCount)
          (compressPrefix schedule wf.linePathWellFormed presentations
            (treeBranchesAtIndex tree schedule presentations)
            data.incidence.atomCount (Nat.le_refl data.incidence.atomCount) history) = history := by
  filter_upwards [ae_blockMeasure_consumedEquations tree d presentations] with block equations
  intro fixed times
  let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    (allEdgeReader tree d fixed block, times)
  let history : Definition73GrowingHistoryPrefix d data.incidence data.incidence.atomCount :=
    schedule.definition73GrowingHistoryTerminalMeasurableEquiv
      (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations state)
  have recovered : terminalOriginalState schedule wf.linePathWellFormed presentations history =
      state := by
    change (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).symm
      (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
        (schedule.definition73GrowingHistoryTerminalMeasurableEquiv
          (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations state))) = state
    rw [schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm_apply_apply]
    exact (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).symm_apply_apply state
  apply decodeCompressedPrefix_compressPrefix_of_consumed_agree
  intro position branch consumed
  have indexEq : Fin.castLE (Nat.le_refl data.incidence.atomCount) position = position := by
    apply Fin.ext
    rfl
  rw [indexEq] at consumed
  have overlap := atomKind_overlap_of_mem tree schedule presentations position branch consumed
  have member := (mem_treeBranchesAtIndex tree schedule presentations position branch).mp consumed
  have zero := equations fixed 0 times (schedule.atomAt position, branch) member
  have same := ordered_branch_eq_of_zero presentations state
    (schedule.atomAt position, branch) overlap zero
  have outgoing := terminalOriginalState_outgoing schedule wf.linePathWellFormed
    presentations position history
  have incoming := terminalOriginalState_incoming schedule wf.linePathWellFormed
    presentations position history
  rw [recovered] at outgoing incoming
  exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pairCoordinates d pair branch)
    outgoing.symm).trans
      (same.trans (congrArg
        (fun pair : PhasePoint d × PhasePoint d => pairCoordinates d pair branch) incoming))

end

end Boltzmann.Molecule.ActualTerminalSourceRecovery
