module

public import Boltzmann.Molecule.ActualTerminalOriginalResidualRow
public import Boltzmann.Molecule.ActualNativeBottomRootPair
public import Boltzmann.Molecule.ActualTerminalPresentationLift
public import Boltzmann.Molecule.Definition73RegularStateFixedPoint

/-!
# The actual complementary zero row decodes the native O update

Use the actual whole-{3} nonowner-copy geometry to choose the fixed-first
presentation, and lift that presentation to the original atom. On the SAME
original ROOT source, the copied strand's two phases are already the same
actual class root. The other strand's top-minus-bottom residual is exactly
the SAME original atom's Bool-true residual, by the termwise tree theorem.
Thus setting just that original residual to zero gives the entire native
O output and the literal all-edge/clock update, without another copied-row
or fixed-output compatibility premise.

The statement is pointwise on every ROOT input. In particular it keeps all
four exact C2012 source cases: owned/owned, untouched/untouched, and both
mixed orientations. It does not relabel the owned/owned diagonal as an
independent residual source, assert that its original row belongs to the
consumed mask, or attach an extra profile/Dirac factor to that row.

The distinct-coordinate residual chart supplies a zero row to this decoder;
its scalar-one transport and earlier-terminal preservation are separate.
No singular measure is inferred from this pointwise identity. Used by the actual complementary-row ordered elimination consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComplementZeroRowDecoder

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCutTreeRegularContact ActualTerminalLocalLaws
open ActualTerminalAtomPartition ActualTerminalClassStarSource
open ActualTerminalOriginalResidualRow ActualTerminalConsumedMask
open ActualNonownerNativeCopyFactor ActualOneFixedOPresentation
open ActualTerminalPresentationLift ActualNativeBottomRootPair
open RawIncidence.Definition73AtomBranchPresentation
open RawIncidence.OvSegment.OriginalChainBranchResidual

noncomputable section

private theorem original_true_row_eq_native_difference
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (atom : (terminalData tree terminal).incidence.Atom)
    (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (direct : Direct (terminalPresentations tree presentations terminal atom) p)
    (kind : (terminalData tree terminal).incidence.atomKind atom = .O)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (roots : RootBlocks tree d) (times : data.incidence.Atom → ℝ) (epsilon : ℝ) :
    let native := terminalState tree d fixed
      (starReader tree d (rootBlockReader tree d roots), times) terminal
    branchPrintedResidual presentations epsilon
        (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
        (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, true) =
      (p.outgoingPhasePair native.1).2 - (p.incomingPhasePair native.1).2 := by
  dsimp only
  have consumed := rootBlockReader_consumedEquations tree d presentations roots fixed epsilon times
  have row := terminal_branchResidual_eq_original tree d presentations epsilon fixed
    (starReader tree d (rootBlockReader tree d roots), times) consumed terminal atom true
  change branchPrintedResidual (terminalPresentations tree presentations terminal) epsilon
      (terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d roots), times) terminal) (atom, true) =
    branchPrintedResidual presentations epsilon
      (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
      (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, true) at row
  rw [← row, branchPrintedResidual_of_overlap _ _ _ (atom, true) kind]
  change (terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d roots), times) terminal).1
      ((terminalData tree terminal).incidence.portEdge
        (terminalPresentations tree presentations terminal atom).topSecond) -
      (terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d roots), times) terminal).1
      ((terminalData tree terminal).incidence.portEdge
        (terminalPresentations tree presentations terminal atom).bottomSecond) = _
  rw [direct.2.2.2, direct.2.1]
  rfl

/-- Only one actual original residual remains to be set to zero. The
copied strand is discharged from the actual class-root readbacks, including
the fixed-top case; no source, row-alignment, or regularity premise is added.
The final equality preserves the complete native state, hence any SAME Q
depending on its phases, fixed boundary, and signed clocks. -/
theorem exists_actual_complement_zero_row_decoder
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (original : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (atom : (terminalData tree terminal).incidence.Atom)
      (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)
      (lifted : data.incidence.Definition73AtomBranchPresentationFamily) (side : Side)
      (first second : Definition73StarEdge (terminalData tree terminal).incidence),
      (terminalData tree terminal).incidence.atomKind atom = .O ∧
      Direct (terminalPresentations tree lifted terminal atom) p ∧
      (nativeFixed tree terminal copy).val =
        (if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0) ∧
      (nativeStar tree terminal copy).val =
        (if side = .bottom then p.topEdgeAtSlot 0 else p.bottomEdgeAtSlot 0) ∧
      first.val = branchBottomEdge (terminalPresentations tree lifted terminal) (atom, true) ∧
      second.val = branchTopEdge (terminalPresentations tree lifted terminal) (atom, true) ∧
      first ≠ nativeStar tree terminal copy ∧ second ≠ nativeStar tree terminal copy ∧
      ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (roots : RootBlocks tree d) (times : data.incidence.Atom → ℝ) (epsilon : ℝ),
        let native := terminalState tree d fixed
          (starReader tree d (rootBlockReader tree d roots), times) terminal
        let row := branchPrintedResidual lifted epsilon
          (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
          (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, true)
        row = (p.outgoingPhasePair native.1).2 - (p.incomingPhasePair native.1).2 ∧
        (p.incomingPhasePair native.1).1 = roots.2 copy.1.val ∧
        (p.outgoingPhasePair native.1).1 = roots.2 copy.1.val ∧
        (row = 0 ↔
          p.outgoingPhasePair native.1 =
              definition73SerialOutput .O epsilon (native.2 atom, p.incomingPhasePair native.1) ∧
          p.updateAllEdgePhaseTimeState native
              (definition73SerialOutput .O epsilon
                (native.2 atom, p.incomingPhasePair native.1), native.2 atom) = native) := by
  obtain ⟨atom, family, side, _one, _only, kind, _fixedCarrier,
    fixedSlot, starSlot, bottom, _top, _comparison⟩ :=
    exists_native_oneFixed_O_presentation tree terminal shape copy
      (terminalPresentations tree original terminal)
  let p := family atom
  obtain ⟨lifted, direct⟩ := exists_terminal_presentation_lift tree original terminal atom p
  have differentBottom : p.bottomEdgeAtSlot 1 ≠ p.bottomEdgeAtSlot 0 := by
    intro equal
    exact (by decide : (1 : Fin 2) ≠ 0)
      (p.bottomEdgeAtSlot_injective (terminalWellFormed tree terminal).linePathWellFormed equal)
  have differentTop : p.topEdgeAtSlot 1 ≠ p.topEdgeAtSlot 0 := by
    intro equal
    exact (by decide : (1 : Fin 2) ≠ 0)
      (p.topEdgeAtSlot_injective (terminalWellFormed tree terminal).linePathWellFormed equal)
  have differentSides (i j : Fin 2) : p.bottomEdgeAtSlot i ≠ p.topEdgeAtSlot j := by
    have bottomEnd : (terminalData tree terminal).incidence.IsBottomEnd (p.bottomEdgeAtSlot i) := by
      fin_cases i
      · exact (bottom _).mpr (Or.inl rfl)
      · exact (bottom _).mpr (Or.inr rfl)
    intro equal
    exact p.not_isBottomEnd_topEdgeAtSlot
      (terminalWellFormed tree terminal).linePathWellFormed j (equal ▸ bottomEnd)
  have firstMember : p.bottomEdgeAtSlot 1 ∈ (terminalData tree terminal).incidence.starEdges := by
    by_contra absent
    have isFixed := ((terminalData tree terminal).incidence.not_mem_starEdges_iff_mem_fixedEndEdges
      (p.bottomEdgeAtSlot 1)).mp absent
    have equal := (_fixedCarrier _).mp isFixed
    rw [fixedSlot] at equal
    cases side with
    | bottom => exact differentBottom (by simpa only [ite_true] using equal)
    | top => exact differentSides 1 0 (by simpa only [reduceCtorEq, ite_false] using equal)
  have secondMember : p.topEdgeAtSlot 1 ∈ (terminalData tree terminal).incidence.starEdges := by
    by_contra absent
    have isFixed := ((terminalData tree terminal).incidence.not_mem_starEdges_iff_mem_fixedEndEdges
      (p.topEdgeAtSlot 1)).mp absent
    have equal := (_fixedCarrier _).mp isFixed
    rw [fixedSlot] at equal
    cases side with
    | bottom => exact differentSides 0 1 (by simpa only [ite_true] using equal.symm)
    | top => exact differentTop (by simpa only [reduceCtorEq, ite_false] using equal)
  let first : Definition73StarEdge (terminalData tree terminal).incidence :=
    ⟨p.bottomEdgeAtSlot 1, firstMember⟩
  let second : Definition73StarEdge (terminalData tree terminal).incidence :=
    ⟨p.topEdgeAtSlot 1, secondMember⟩
  have firstDifferent : first ≠ nativeStar tree terminal copy := by
    intro equal
    have label := congrArg Subtype.val equal
    rw [starSlot] at label
    cases side with
    | bottom => exact differentSides 1 0 (by simpa only [ite_true] using label)
    | top => exact differentBottom (by simpa only [reduceCtorEq, ite_false] using label)
  have secondDifferent : second ≠ nativeStar tree terminal copy := by
    intro equal
    have label := congrArg Subtype.val equal
    rw [starSlot] at label
    cases side with
    | bottom => exact differentTop (by simpa only [ite_true] using label)
    | top => exact differentSides 0 1 (by simpa only [reduceCtorEq, ite_false] using label.symm)
  have firstSlot : first.val =
      branchBottomEdge (terminalPresentations tree lifted terminal) (atom, true) := by
    change (terminalData tree terminal).incidence.portEdge p.bottomSecond =
      (terminalData tree terminal).incidence.portEdge
        (terminalPresentations tree lifted terminal atom).bottomSecond
    rw [direct.2.1]
  have secondSlot : second.val =
      branchTopEdge (terminalPresentations tree lifted terminal) (atom, true) := by
    change (terminalData tree terminal).incidence.portEdge p.topSecond =
      (terminalData tree terminal).incidence.portEdge
        (terminalPresentations tree lifted terminal atom).topSecond
    rw [direct.2.2.2]
  refine ⟨atom, p, lifted, side, first, second, kind, direct, fixedSlot, starSlot,
    firstSlot, secondSlot, firstDifferent, secondDifferent, ?_⟩
  intro d fixed roots times epsilon
  let native := terminalState tree d fixed
    (starReader tree d (rootBlockReader tree d roots), times) terminal
  let row := branchPrintedResidual lifted epsilon
    (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
    (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, true)
  have rowEq : row = (p.outgoingPhasePair native.1).2 -
      (p.incomingPhasePair native.1).2 :=
    original_true_row_eq_native_difference tree terminal atom p lifted direct kind
      d fixed roots times epsilon
  have incoming : (p.incomingPhasePair native.1).1 = roots.2 copy.1.val := by
    change native.1 (p.bottomEdgeAtSlot 0) = _
    cases side with
    | bottom =>
        simp only [ite_true] at fixedSlot
        rw [← fixedSlot]
        exact fixed_state_root tree terminal copy d fixed roots times
    | top =>
        simp only [reduceCtorEq, ite_false] at starSlot
        rw [← starSlot]
        exact star_state_root tree terminal copy d fixed roots times
  have outgoing : (p.outgoingPhasePair native.1).1 = roots.2 copy.1.val := by
    change native.1 (p.topEdgeAtSlot 0) = _
    cases side with
    | bottom =>
        simp only [ite_true] at starSlot
        rw [← starSlot]
        exact star_state_root tree terminal copy d fixed roots times
    | top =>
        simp only [reduceCtorEq, ite_false] at fixedSlot
        rw [← fixedSlot]
        exact fixed_state_root tree terminal copy d fixed roots times
  refine ⟨rowEq, incoming, outgoing, ?_⟩
  constructor
  · intro zero
    have second : (p.outgoingPhasePair native.1).2 =
        (p.incomingPhasePair native.1).2 := sub_eq_zero.mp (rowEq.symm.trans zero)
    have pair : p.outgoingPhasePair native.1 =
        definition73SerialOutput .O epsilon (native.2 atom, p.incomingPhasePair native.1) :=
      Prod.ext (outgoing.trans incoming.symm) second
    refine ⟨pair, ?_⟩
    rw [← pair]
    exact p.updateAllEdgePhaseTimeState_kernelOutputCoordinates native
  · rintro ⟨pair, _update⟩
    have second := congrArg Prod.snd pair
    change (p.outgoingPhasePair native.1).2 = (p.incomingPhasePair native.1).2 at second
    change row = 0
    rw [rowEq, second, sub_self]

end

end Boltzmann.Molecule.ActualComplementZeroRowDecoder
