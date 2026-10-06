module

public import Boltzmann.Molecule.Section14OriginalTreeFreeUpdate

/-!
# Section 14: actual original free-top angular integration

This applies the exact two-slot formula to the free line selected by the
original tree. Every background live tuple and the complete actual past
are retained. No caller supplies a chart alignment or source identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory BackwardPrefixSuccessor BackwardPrefixJoint
open FixedTopSlotSurface CollisionJointReversal FixedTopLiveLineSurface
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem angular_using_top
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (slot : Fin 2) (topFirst : PhasePoint d)
    (spectators : Spectators d
      (actualBottomOwnerPair schedule presentations index).1
      (actualBottomOwnerPair schedule presentations index).2)
    (top : PhasePoint d → Definition73LinePhaseConfiguration d M)
    (chartEq : ∀ phase : PhasePoint d,
      (definition73TwoLinePhaseMeasurableEquiv (d := d)
        (actualBottomOwnerPair schedule presentations index).1
        (actualBottomOwnerPair schedule presentations index).2
        (actualBottomOwnerPair_distinct schedule path presentations index)).symm
        (topAtSlot slot topFirst phase, spectators) = top phase)
    {Q : Definition73LinePhaseConfiguration d M ×
      Definition73GrowingHistoryPrefix d M (index.val + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let owners := actualBottomOwnerPair schedule presentations index
    let kind := M.atomKind (schedule.atomAt index)
    let phaseFlip := fun phase : PhasePoint d =>
      match kind with | .C => (phase.1, -phase.2) | .O => phase
    let outputFlip := fun output : ℝ × (PhasePoint d × PhasePoint d) =>
      match kind with | .C => reverseOutput output | .O => output
    let anchor := phaseFlip topFirst
    (∫⁻ second : PhasePoint d, ∫⁻ history, Q (top second, history)
      ∂backwardPrefixKernel schedule path presentations epsilon (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) (top second)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          let second :=
            (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
          let originalSecond := phaseFlip second
          let recovered := outputFlip (time, definition73SerialOutput kind epsilon (time, (anchor, second)))
          let output := if slot = 0 then recovered else definition73LocalTimePhaseBranchSwap d recovered
          ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
            ∫⁻ past, Q (top originalSecond, definition73GrowingHistoryAppend index.val
              (past, (actualTopOutputPair schedule presentations index (top originalSecond), output.1)))
              ∂backwardPrefixKernel schedule path presentations epsilon index.val (Nat.le_of_lt index.isLt)
                (Function.update (Function.update (top originalSecond) owners.1 output.2.1)
                  owners.2 output.2.2)
          ∂volume ∂HardSphere.collisionSphereMeasure d := by
  have same : (fun phase : PhasePoint d =>
      (definition73TwoLinePhaseMeasurableEquiv (d := d)
        (actualBottomOwnerPair schedule presentations index).1
        (actualBottomOwnerPair schedule presentations index).2
        (actualBottomOwnerPair_distinct schedule path presentations index)).symm
        (topAtSlot slot topFirst phase, spectators)) = top := funext chartEq
  subst top
  exact section14_lintegral_backwardPrefix_atSlot_angular schedule path presentations index hd he slot topFirst spectators hQ

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

/-- The actual original free phase, in its actual original owner, is
integrated by the mixed C/O angular formula. Slot, anchor and spectator
alignment are produced internally from the original tree. -/
theorem section14_lintegral_originalTree_free_step {d : ℕ}
    (index : Fin (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.atomCount)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (base : Definition73LinePhaseConfiguration d (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence)
    {Q : Definition73LinePhaseConfiguration d (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence ×
      Definition73GrowingHistoryPrefix d (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence (index.val + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let B := M.section14RootBoundary uniqueRoot connected hasAtom
    let freeLine := M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index
    let slot := M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index
    let anchorLine := M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index
    let owners := actualBottomOwnerPair schedule presentations index
    let top := fun phase : PhasePoint d => Function.update base freeLine phase
    let kind := B.data.incidence.atomKind (schedule.atomAt index)
    let phaseFlip := fun phase : PhasePoint d =>
      match kind with | .C => (phase.1, -phase.2) | .O => phase
    let outputFlip := fun output : ℝ × (PhasePoint d × PhasePoint d) =>
      match kind with | .C => reverseOutput output | .O => output
    let anchor := phaseFlip (base anchorLine)
    (∫⁻ phase : PhasePoint d, ∫⁻ history, Q (top phase, history)
      ∂backwardPrefixKernel schedule B.wellFormed.linePathWellFormed presentations epsilon (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) (top phase)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          let second :=
            (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
          let originalSecond := phaseFlip second
          let recovered := outputFlip (time, definition73SerialOutput kind epsilon (time, (anchor, second)))
          let output := if slot = 0 then recovered else definition73LocalTimePhaseBranchSwap d recovered
          ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
            ∫⁻ past, Q (top originalSecond, definition73GrowingHistoryAppend index.val
              (past, (actualTopOutputPair schedule presentations index (top originalSecond), output.1)))
              ∂backwardPrefixKernel schedule B.wellFormed.linePathWellFormed presentations epsilon index.val
                (Nat.le_of_lt index.isLt)
                (Function.update (Function.update (top originalSecond) owners.1 output.2.1)
                  owners.2 output.2.2)
          ∂volume ∂HardSphere.collisionSphereMeasure d := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let owners := actualBottomOwnerPair schedule presentations index
  let chart := definition73TwoLinePhaseMeasurableEquiv (d := d) owners.1 owners.2
    (actualBottomOwnerPair_distinct schedule B.wellFormed.linePathWellFormed presentations index)
  exact angular_using_top schedule B.wellFormed.linePathWellFormed presentations index hd he
    (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
    (base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index))
    (chart base).2
    (fun phase => Function.update base
      (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) phase)
    (M.section14OriginalTree_free_update_chart uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index base) hQ

end

end Boltzmann.Molecule.LabeledMolecule
