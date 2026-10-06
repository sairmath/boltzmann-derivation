module

public import Boltzmann.Molecule.ActualComplementFamilySelection
public import Boltzmann.Molecule.ActualCommonPresentationResidual
public import Boltzmann.Molecule.ActualOrderedNativeElimination
public import Boltzmann.Molecule.ActualOrderedComplementZero

/-!
# Actual simultaneous complementary zero and every selected native O output

Construct one original family and the actual unconsumed/consumed partition
from whole-{3} nonowner-copy geometry. Apply the actual simultaneous residual
source theorem ONLY to the unconsumed subcarrier. The SAME chosen tags and
joint chart retain its original full-clock/profile integral equality.
The same selected incoming tags also read the actual native incoming pair,
including its copied class root, before any radial or printed-flux consumer.

At the joint inverse with every selected residual zero, all ORIGINAL
selected terminals, including the consumed complement, satisfy their full
native O output and all-edge/time update. The unconsumed rows vanish by the
joint inverse readback; consumed rows vanish by the actual original ROOT
consumed equations. Direct port comparison transports these very rows to
the constructed local C2039 decoders. No source or alignment oracle enters.

Every family, atom, native presentation, partition and root tag is chosen
before dimension, fixed tuple, signed clocks, epsilon, profiles or Q.
The actual terminal-order residual-step subsequence reaches this same joint
zero and hence the same native output for every original selected terminal.
This is not deletion of other terminals. These pointwise conclusions and
the positive-profile law do not identify a singular native composition or
certify a full operation list.
Empty selections and all untouched/empty-component coordinates are retained.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSimultaneousNativeZero

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCutTreeRegularContact ActualTerminalLocalLaws ActualTerminalAtomPartition
open ActualTerminalClassStarSource ActualTerminalPartnerSourceChart
open ActualTerminalConsumedMask ActualTreeConsumedMasks ActualNonownerNativeCopyFactor
open ActualComplementFamilySelection ActualCommonPresentationResidual
open ActualOrderedNativeElimination MaskedVectorRemainder
open ActualOrderedComplementZero ActualJointZeroFold
open RawIncidence.Definition73AtomBranchPresentation
open RawIncidence.OvSegment.OriginalChainBranchResidual
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))

local notation "I" => {terminal : TerminalComponent tree // terminal ∈ parts}

/-- One actual choice supplies BOTH the full-clock profile integral and
the simultaneous native O zero decoder. The chart is not chosen again
after fixing the observable, and consumed selected rows are not omitted. -/
theorem exists_actual_simultaneous_native_zero
    (original : data.incidence.Definition73AtomBranchPresentationFamily)
    (shape : ∀ i : I,
      (terminalData tree i.val).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : (i : I) → NonOwnerBondAt tree i.val) :
    ∃ (atom : (i : I) → (terminalData tree i.val).incidence.Atom)
      (p : (i : I) →
        (terminalData tree i.val).incidence.Definition73AtomBranchPresentation (atom i))
      (side : I → Side)
      (common : data.incidence.Definition73AtomBranchPresentationFamily)
      (unconsumed consumed : Finset (TerminalComponent tree))
      (inside : unconsumed ⊆ parts),
      let keep : ↥unconsumed → I := fun i => ⟨i.val, inside i.property⟩
      ∃ (incoming outgoing : ↥unconsumed → RootCoordinate tree)
        (different : ∀ i : ↥unconsumed, incoming i ≠ outgoing i)
        (ownIncoming : ∀ i : ↥unconsumed, rootCoordinateOwner tree (incoming i) = i.val)
        (ownOutgoing : ∀ i : ↥unconsumed, rootCoordinateOwner tree (outgoing i) = i.val),
        (∀ i : I,
          (terminalData tree i.val).incidence.atomKind (atom i) = .O ∧
          Direct (terminalPresentations tree common i.val (atom i)) (p i) ∧
          (nativeFixed tree i.val (copy i)).val =
            (if side i = .bottom then (p i).bottomEdgeAtSlot 0 else (p i).topEdgeAtSlot 0) ∧
          (nativeStar tree i.val (copy i)).val =
            (if side i = .bottom then (p i).topEdgeAtSlot 0 else (p i).bottomEdgeAtSlot 0)) ∧
        consumed ⊆ parts ∧ Disjoint unconsumed consumed ∧ unconsumed ∪ consumed = parts ∧
        (∀ i : I, i.val ∈ unconsumed ↔
          (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) ∉ treeConsumedMask tree common) ∧
        (∀ i : I, i.val ∈ consumed ↔
          (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) ∈ treeConsumedMask tree common) ∧
        (∀ originalAtom : data.incidence.Atom,
          ((terminalAtomSigmaEquiv tree).symm originalAtom).1 ∉ parts →
            common originalAtom = original originalAtom) ∧
        (∀ (i : ↥unconsumed) (d : ℕ)
          (fixed : Definition73FixedPhaseConfiguration d data.incidence)
          (epsilon : ℝ) (times : data.incidence.Atom → ℝ) (roots : RootBlocks tree d),
          branchPrintedResidual common epsilon
              (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
              (terminalAtomSigmaEquiv tree ⟨i.val, atom (keep i)⟩, true) =
            Sum.elim roots.1 roots.2 (outgoing i) - Sum.elim roots.1 roots.2 (incoming i)) ∧
        (∀ (i : ↥unconsumed) (d : ℕ)
          (fixed : Definition73FixedPhaseConfiguration d data.incidence)
          (times : data.incidence.Atom → ℝ) (roots : RootBlocks tree d),
          let native := terminalState tree d fixed
            (starReader tree d (rootBlockReader tree d roots), times) i.val
          (p (keep i)).incomingPhasePair native.1 =
            (roots.2 (copy (keep i)).1.val, Sum.elim roots.1 roots.2 (incoming i))) ∧
        (∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
          (epsilon : ℝ)
          (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
          (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
          (_hv : ∀ a b, Measurable (vectors a b)) (_hr : ∀ a, Measurable (radial a))
          (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
          (_hQ : Measurable Q),
          let originalAtom := fun i : ↥unconsumed =>
            terminalAtomSigmaEquiv tree ⟨i.val, atom (keep i)⟩
          let mask := treeConsumedMask tree common
          let extractionMask := mask ∪ Finset.univ.image
            (fun i : ↥unconsumed => (originalAtom i, true))
          (∫⁻ roots,
            (∫⁻ times : data.incidence.Atom → ℝ,
              maskedRemainderDensity common epsilon mask vectors radial Q
                (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
              ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ)))
            ∂rootBlockMeasure tree d) =
            ∫⁻ residual : ↥unconsumed → PhasePoint d,
              (∫⁻ spectators,
                (∫⁻ times : data.incidence.Atom → ℝ,
                  (let roots := (simultaneousResidualChart tree unconsumed incoming outgoing
                      different ownIncoming ownOutgoing d).symm (residual, spectators)
                   (∏ i : ↥unconsumed, vectors (originalAtom i) true (residual i)) *
                    maskedRemainderDensity common epsilon extractionMask vectors radial Q
                      (allEdgeReader tree d fixed (rootBlockReader tree d roots), times))
                  ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ)))
                ∂Measure.pi (fun _ : {other : RootCoordinate tree // other ∉ Set.range outgoing} =>
                  (volume : Measure (PhasePoint d))))
              ∂Measure.pi (fun _ : ↥unconsumed => (volume : Measure (PhasePoint d)))) ∧
        (∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
          (epsilon : ℝ) (times : data.incidence.Atom → ℝ)
          (spectators : {other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d)
          (i : I),
          let roots := (simultaneousResidualChart tree unconsumed incoming outgoing
            different ownIncoming ownOutgoing d).symm (0, spectators)
          let native := terminalState tree d fixed
            (starReader tree d (rootBlockReader tree d roots), times) i.val
          (p i).outgoingPhasePair native.1 = definition73SerialOutput .O epsilon
              (native.2 (atom i), (p i).incomingPhasePair native.1) ∧
          (p i).updateAllEdgePhaseTimeState native
              (definition73SerialOutput .O epsilon
                (native.2 (atom i), (p i).incomingPhasePair native.1),
                native.2 (atom i)) = native) ∧
        (∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
          (epsilon : ℝ) (times : data.incidence.Atom → ℝ)
          (residual : ↥unconsumed → PhasePoint d)
          (spectators : {other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d)
          (i : I),
          let chart := simultaneousResidualChart tree unconsumed incoming outgoing
            different ownIncoming ownOutgoing d
          let roots := (selectedExecutionOrder tree unconsumed).foldl
            (zeroComplement tree unconsumed incoming outgoing different d)
            (chart.symm (residual, spectators))
          let native := terminalState tree d fixed
            (starReader tree d (rootBlockReader tree d roots), times) i.val
          (p i).outgoingPhasePair native.1 = definition73SerialOutput .O epsilon
              (native.2 (atom i), (p i).incomingPhasePair native.1) ∧
          (p i).updateAllEdgePhaseTimeState native
              (definition73SerialOutput .O epsilon
                (native.2 (atom i), (p i).incomingPhasePair native.1),
                native.2 (atom i)) = native) := by
  classical
  obtain ⟨atom, p, localFamily, side, first, second, common, unconsumed, consumed,
    localSpec, commonSpec, inside, consumedSubset, disjoint, cover,
    unconsumedIff, consumedIff, outside⟩ :=
    exists_actual_complement_family_selection tree parts original shape copy
  let keep : ↥unconsumed → I := fun i => ⟨i.val, inside i.property⟩
  have kind (i : I) := (localSpec i).1
  have localDirect (i : I) := (localSpec i).2.1
  have fixedSlot (i : I) := (localSpec i).2.2.1
  have starSlot (i : I) := (localSpec i).2.2.2.1
  have firstDifferent (i : I) := (localSpec i).2.2.2.2.2.2.1
  have secondDifferent (i : I) := (localSpec i).2.2.2.2.2.2.2.1
  have decoder (i : I) := (localSpec i).2.2.2.2.2.2.2.2
  have unmarked (i : ↥unconsumed) :
      (terminalAtomSigmaEquiv tree ⟨i.val, atom (keep i)⟩, true) ∉
        treeConsumedMask tree common := (unconsumedIff (keep i)).mp i.property
  obtain ⟨incoming, outgoing, different, ownIncoming, ownOutgoing, rows, incomingRead, profile⟩ :=
    exists_actual_simultaneous_complement_profile_integral tree unconsumed common
      (fun i => shape (keep i)) (fun i => copy (keep i)) (fun i => atom (keep i))
      (fun i => kind (keep i)) (fun i => first (keep i)) (fun i => second (keep i))
      (fun i => (commonSpec (keep i)).2.1) (fun i => (commonSpec (keep i)).2.2)
      (fun i => firstDifferent (keep i)) (fun i => secondDifferent (keep i)) unmarked
  have nativeIncoming (i : ↥unconsumed) (d : ℕ)
      (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (times : data.incidence.Atom → ℝ) (roots : RootBlocks tree d) :
      let native := terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d roots), times) i.val
      (p (keep i)).incomingPhasePair native.1 =
        (roots.2 (copy (keep i)).1.val, Sum.elim roots.1 roots.2 (incoming i)) := by
    let native := terminalState tree d fixed
      (starReader tree d (rootBlockReader tree d roots), times) i.val
    apply Prod.ext
    · exact (decoder (keep i) d fixed roots times 0).2.1
    · have label : (first (keep i)).val =
          (terminalData tree i.val).incidence.portEdge (p (keep i)).bottomSecond := by
        rw [(commonSpec (keep i)).2.1]
        change (terminalData tree i.val).incidence.portEdge
            (terminalPresentations tree common i.val (atom (keep i))).bottomSecond =
          (terminalData tree i.val).incidence.portEdge (p (keep i)).bottomSecond
        exact congrArg (terminalData tree i.val).incidence.portEdge
          (commonSpec (keep i)).1.2.1
      change native.1 ((terminalData tree i.val).incidence.portEdge
        (p (keep i)).bottomSecond) = _
      rw [← label]
      exact incomingRead i d fixed times roots
  have nativeZero : ∀ (d : ℕ)
      (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (epsilon : ℝ) (times : data.incidence.Atom → ℝ)
      (spectators : {other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d)
      (i : I),
      let roots := (simultaneousResidualChart tree unconsumed incoming outgoing
        different ownIncoming ownOutgoing d).symm (0, spectators)
      let native := terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d roots), times) i.val
      (p i).outgoingPhasePair native.1 = definition73SerialOutput .O epsilon
          (native.2 (atom i), (p i).incomingPhasePair native.1) ∧
      (p i).updateAllEdgePhaseTimeState native
          (definition73SerialOutput .O epsilon
            (native.2 (atom i), (p i).incomingPhasePair native.1),
            native.2 (atom i)) = native := by
    intro d fixed epsilon times spectators i
    let chart := simultaneousResidualChart tree unconsumed incoming outgoing
      different ownIncoming ownOutgoing d
    let roots := chart.symm (0, spectators)
    have commonZero : branchPrintedResidual common epsilon
        (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
        (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) = 0 := by
      by_cases selected : i.val ∈ unconsumed
      · let j : ↥unconsumed := ⟨i.val, selected⟩
        have row := rows j d fixed epsilon times roots
        have read := simultaneousResidualChart_inverse_readback tree unconsumed incoming outgoing
          different ownIncoming ownOutgoing d 0 spectators
        change branchPrintedResidual common epsilon
          (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
          (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) =
            Sum.elim roots.1 roots.2 (outgoing j) -
              Sum.elim roots.1 roots.2 (incoming j) at row
        rw [row, read.1 j, read.2 ⟨incoming j,
          incoming_not_selected tree unconsumed incoming outgoing different
            ownIncoming ownOutgoing j⟩]
        simp only [Pi.zero_apply, zero_add, sub_self]
      · have marked : (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) ∈
            treeConsumedMask tree common := by
          by_contra absent
          exact selected ((unconsumedIff i).mpr absent)
        exact rootBlockReader_consumedEquations tree d common roots fixed epsilon times
          (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) marked
    have sameRow := original_true_row_eq_of_direct tree i.val (atom i) (p i)
      common (localFamily i) (commonSpec i).1 (localDirect i) (kind i)
      d fixed roots times epsilon
    have localZero : branchPrintedResidual (localFamily i) epsilon
        (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
        (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) = 0 :=
      sameRow.symm.trans commonZero
    exact ((decoder i d fixed roots times epsilon).2.2.2).mp localZero
  refine ⟨atom, p, side, common, unconsumed, consumed, inside,
    incoming, outgoing, different, ownIncoming, ownOutgoing,
    (fun i => ⟨kind i, (commonSpec i).1, fixedSlot i, starSlot i⟩),
    consumedSubset, disjoint, cover, unconsumedIff, consumedIff, outside,
    rows, nativeIncoming, profile, nativeZero, ?_⟩
  intro d fixed epsilon times residual spectators i
  dsimp only
  rw [selectedExecutionOrder_zero_fold tree unconsumed incoming outgoing different
    ownIncoming ownOutgoing d residual spectators]
  exact nativeZero d fixed epsilon times spectators i

end

end Boltzmann.Molecule.ActualSimultaneousNativeZero
