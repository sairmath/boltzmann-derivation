module

public import Boltzmann.Molecule.ActualTerminalRetainedTransport
public import Boltzmann.Molecule.ActualTerminalScheduleCoordinates
public import Boltzmann.Molecule.ActualMaskHistoryPacking

/-!
# Own-source decoder recovery in actual complete-tree coordinates

The literal original source, ALL original fixed phases and signed clocks
use C1962 scalar-one native coordinate transport. C1956 recovery gives
complete decoded-history and all-edge/time recovery on ONE own-source
AE set before every fixed and time choice. No new source, diagonal or
recovery premise is supplied. This is the original-profile limit consumer
bridge, not terminal contact-kernel or full operation-sequence closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalDecodedSource

open Classical MeasureTheory
open ActualProfileCutTree ActualTerminalClassStarSource
open ActualTerminalRetainedTransport ActualTerminalScheduleCoordinates
open ActualTerminalSourceRecovery ActualMaskPrefixCoordinates ActualMaskHistoryPacking
open ConsumedBranchLocalCompression MaskedOverlapLocalDisintegration

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}

private theorem packed_compression
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (masks : Fin data.incidence.atomCount → Finset Bool) (d count : ℕ) (bound : count ≤ data.incidence.atomCount)
    (history : Definition73GrowingHistoryPrefix d data.incidence count) :
    prefixMeasurableEquiv schedule wf.linePathWellFormed presentations masks d count bound
      (history.1, fun index =>
        compressOutput (masks (Fin.castLE bound index)) (history.2 index)) =
      compressPrefix schedule wf.linePathWellFormed presentations masks count bound history := by
  revert bound
  induction count with
  | zero =>
      intro bound
      rfl
  | succ count ih =>
      intro bound
      apply Prod.ext
      · exact ih (definition73GrowingHistoryTruncation (Nat.le_succ count) history)
          (Nat.le_trans (Nat.le_succ count) bound)
      · rfl

private theorem scheduled_coordinates_eq_projection
    (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ)
    (input : (PhaseBlocks tree d ×
      Definition73FixedPhaseConfiguration d data.incidence) × Definition73RealAtomTimes data.incidence) :
    let history := definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations
      (allEdgeReader tree d input.1.2 input.1.1, input.2)
    let coordinates := originalHybridCoordinates tree presentations d input
    (coordinates.1,
      scheduleMeasurableEquiv tree schedule presentations d coordinates.2) =
      projectHistory schedule
        (treeBranchesAtIndex tree schedule presentations) history := by
  dsimp only
  apply Prod.ext
  · funext bottom
    rfl
  · funext index
    apply Prod.ext
    · funext branch
      rcases branch with ⟨branch, remaining⟩
      cases branch <;> rfl
    · rfl

/-- Complete decoded-history AND all-edge/time readback on one full-measure
set of the OWN original tree blocks, before all fixed and clock choices. -/
theorem ae_originalBlock_decodedHistory
    (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) :
    ∀ᵐ block ∂blockMeasure tree d,
      ∀ fixed : Definition73FixedPhaseConfiguration d data.incidence, ∀ times : Definition73RealAtomTimes data.incidence,
        let history := definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations
          (allEdgeReader tree d fixed block, times)
        let coordinates := originalHybridCoordinates tree presentations d
          ((block, fixed), times)
        let decoded := decodedHistory schedule wf.linePathWellFormed presentations
          (treeBranchesAtIndex tree schedule presentations) coordinates.1
          (scheduleMeasurableEquiv tree schedule presentations d coordinates.2)
        decoded = history ∧
          (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).symm decoded =
            (allEdgeReader tree d fixed block, times) := by
  filter_upwards [ae_decode_compress_original_history tree schedule presentations d] with block recovered
  intro fixed times
  let masks := treeBranchesAtIndex tree schedule presentations
  let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    (allEdgeReader tree d fixed block, times)
  let history := definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations state
  let coordinates := originalHybridCoordinates tree presentations d
    ((block, fixed), times)
  let decoded := decodedHistory schedule wf.linePathWellFormed presentations masks coordinates.1
    (scheduleMeasurableEquiv tree schedule presentations d coordinates.2)
  have projected : (coordinates.1,
      scheduleMeasurableEquiv tree schedule presentations d coordinates.2) =
      projectHistory schedule masks history :=
    scheduled_coordinates_eq_projection tree schedule presentations d
      ((block, fixed), times)
  have packed := packed_compression (wf := wf) schedule presentations masks d data.incidence.atomCount
    (Nat.le_refl _) (schedule.definition73GrowingHistoryTerminalMeasurableEquiv history)
  change prefixMeasurableEquiv schedule wf.linePathWellFormed presentations masks d data.incidence.atomCount
      (Nat.le_refl _) (projectHistory schedule masks history) =
    compressPrefix schedule wf.linePathWellFormed presentations masks data.incidence.atomCount (Nat.le_refl _)
      (schedule.definition73GrowingHistoryTerminalMeasurableEquiv history) at packed
  have prefixRecovered : decodeCompressedPrefix schedule wf.linePathWellFormed presentations masks
      data.incidence.atomCount (Nat.le_refl _)
      (compressPrefix schedule wf.linePathWellFormed presentations masks data.incidence.atomCount (Nat.le_refl _)
        (schedule.definition73GrowingHistoryTerminalMeasurableEquiv history)) =
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv history := recovered fixed times
  have historyEq : decoded = history := by
    change schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
      (decodeCompressedPrefix schedule wf.linePathWellFormed presentations masks data.incidence.atomCount (Nat.le_refl _)
        (prefixMeasurableEquiv schedule wf.linePathWellFormed presentations masks d data.incidence.atomCount (Nat.le_refl _)
          (coordinates.1,
            scheduleMeasurableEquiv tree schedule presentations d coordinates.2))) =
      history
    have packedProjected := congrArg
      (prefixMeasurableEquiv schedule wf.linePathWellFormed presentations masks d data.incidence.atomCount (Nat.le_refl _))
      projected
    have decodedPrefix := congrArg
      (decodeCompressedPrefix schedule wf.linePathWellFormed presentations masks data.incidence.atomCount (Nat.le_refl _))
      (packedProjected.trans packed)
    exact (congrArg schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
      (decodedPrefix.trans prefixRecovered)).trans
      (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm_apply_apply history)
  change decoded = history ∧
    (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).symm decoded = state
  refine ⟨historyEq, ?_⟩
  rw [historyEq]
  exact (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).symm_apply_apply state

end

end Boltzmann.Molecule.ActualTerminalDecodedSource
